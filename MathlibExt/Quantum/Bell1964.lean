/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum

/-!
# Bell's three-setting inequality

The correlations in Bell's 1964 inequality are expectations of products of local responses to a
shared hidden variable. The singlet correlation is taken to be the negative real inner product;
no derivation of the singlet law from quantum mechanics is needed for the contradiction.

Source: J. S. Bell, *On the Einstein Podolsky Rosen paradox*, §§II, IV, equations (2), (3), (15).
https://doi.org/10.1103/PhysicsPhysiqueFizika.1.195
-/

open MeasureTheory InnerProductGeometry

namespace Bell1964

/-- The correlation of two local responses, averaged over a shared hidden variable. -/
@[expose] public noncomputable def correlation {Ω S : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : S → Ω → ℝ) (a b : S) : ℝ := ∫ ω, A a ω * B b ω ∂μ

/-- Spin-measurement settings: the unit sphere in real three-dimensional Euclidean space. -/
public abbrev Direction := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The singlet correlation law for two spin directions, taken as input from quantum mechanics. -/
@[expose] public noncomputable def singlet (a b : Direction) : ℝ := -inner ℝ a.val b.val

private theorem integrable_prod {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ ω, |f ω| = 1) (hg' : ∀ ω, |g ω| = 1) : Integrable (fun ω ↦ f ω * g ω) μ := by
  apply (integrable_const (μ := μ) (1 : ℝ)).mono' (hf.mul hg).aestronglyMeasurable
  exact ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs, hf', hg']

private theorem local_bound {Ω S : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A B : S → Ω → ℝ) (hA : ∀ s, Measurable (A s))
    (hB : ∀ s, Measurable (B s)) (hA₁ : ∀ s ω, |A s ω| = 1) (hB₁ : ∀ s ω, |B s ω| = 1)
    (a b c : S) (hb : ∀ᵐ ω ∂μ, B b ω = -A b ω) (hc : ∀ᵐ ω ∂μ, B c ω = -A c ω) :
    |correlation μ A B a b - correlation μ A B a c| ≤ 1 + correlation μ A B b c := by
  have hint (i j : S) := integrable_prod (μ := μ) (hA i) (hB j) (hA₁ i) (hB₁ j)
  unfold correlation
  rw [← integral_sub (hint a b) (hint a c)]
  apply abs_integral_le_integral_abs.trans_eq
  calc
    ∫ ω, |A a ω * B b ω - A a ω * B c ω| ∂μ = ∫ ω, 1 + A b ω * B c ω ∂μ := by
      apply integral_congr_ae
      filter_upwards [hb, hc] with ω eb ec
      rw [← mul_sub, abs_mul, hA₁, one_mul, eb, ec]
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (hA₁ b ω) with h | h <;>
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (hA₁ c ω) with k | k <;>
        norm_num [h, k]
    _ = 1 + ∫ ω, A b ω * B c ω ∂μ := by
      rw [integral_add (integrable_const _) (hint b c)]
      simp

private theorem norm_direction (a : Direction) : ‖a.val‖ = 1 := mem_sphere_zero_iff_norm.mp a.prop

private theorem singlet_values {a b c : Direction} (hab : angle a.val b.val = Real.pi / 3)
    (hbc : angle b.val c.val = Real.pi / 3) (hac : angle a.val c.val = 2 * Real.pi / 3) :
    |singlet a b - singlet a c| = 1 ∧ 1 + singlet b c = 1 / 2 := by
  have dot (x y : Direction) :=
    inner_eq_cos_angle_of_norm_eq_one (norm_direction x) (norm_direction y)
  simp only [singlet, dot, hab, hbc, hac, Real.cos_pi_div_three]
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

private noncomputable def planar (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos θ, Real.sin θ, 0]

private theorem planar_inner (θ φ : ℝ) : inner ℝ (planar θ) (planar φ) = Real.cos (θ - φ) := by
  simp [planar, PiLp.inner_apply, Fin.sum_univ_succ, Real.cos_sub, mul_comm]

private theorem norm_planar (θ : ℝ) : ‖planar θ‖ = 1 := by
  have h := planar_inner θ θ
  rw [real_inner_self_eq_norm_sq, sub_self, Real.cos_zero] at h
  nlinarith [norm_nonneg (planar θ)]

private theorem angle_planar {θ φ : ℝ} (h₀ : 0 ≤ θ - φ) (hπ : θ - φ ≤ Real.pi) :
    angle (planar θ) (planar φ) = θ - φ := by
  simp [angle, planar_inner, norm_planar, Real.arccos_cos h₀ hπ]

private theorem planar_witness : ∃ a b c : Direction,
    a.val 2 = 0 ∧ b.val 2 = 0 ∧ c.val 2 = 0 ∧ angle a.val b.val = Real.pi / 3 ∧
    angle b.val c.val = Real.pi / 3 ∧ angle a.val c.val = 2 * Real.pi / 3 ∧
    1 + singlet b c < |singlet a b - singlet a c| := by
  let dir (θ : ℝ) : Direction := ⟨planar θ, mem_sphere_zero_iff_norm.mpr (norm_planar θ)⟩
  have hp := Real.pi_pos
  have hab : angle (dir (2 * Real.pi / 3)).val (dir (Real.pi / 3)).val = Real.pi / 3 := by
    rw [angle_planar (by linarith) (by linarith)]
    ring
  have hbc : angle (dir (Real.pi / 3)).val (dir 0).val = Real.pi / 3 := by
    rw [angle_planar (by linarith) (by linarith), sub_zero]
  have hac : angle (dir (2 * Real.pi / 3)).val (dir 0).val = 2 * Real.pi / 3 := by
    rw [angle_planar (by linarith) (by linarith), sub_zero]
  refine ⟨_, _, _, rfl, rfl, rfl, hab, hbc, hac, ?_⟩
  obtain ⟨hl, hr⟩ := singlet_values hab hbc hac
  rw [hl, hr]
  norm_num

universe u

/-- Bell's 1964 inequality and its violation by the singlet correlation. Local measurable sign
responses obey the bound when they anticorrelate almost surely at the two settings in question.
For unit directions with angles π/3, π/3 and 2π/3, the singlet law gives 1 on the left and 1/2 on
the right. Such directions exist even in the equatorial plane. -/
public theorem bell_1964 :
    (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A B : Direction → Ω → ℝ), (∀ s, Measurable (A s)) → (∀ s, Measurable (B s)) →
      (∀ s ω, |A s ω| = 1) → (∀ s ω, |B s ω| = 1) → ∀ a b c,
      (∀ᵐ ω ∂μ, B b ω = -A b ω) → (∀ᵐ ω ∂μ, B c ω = -A c ω) →
      |correlation μ A B a b - correlation μ A B a c| ≤ 1 + correlation μ A B b c) ∧
    (∀ a b c : Direction, angle a.val b.val = Real.pi / 3 → angle b.val c.val = Real.pi / 3 →
      angle a.val c.val = 2 * Real.pi / 3 → |singlet a b - singlet a c| = 1 ∧
      1 + singlet b c = 1 / 2) ∧
    ∃ a b c : Direction, a.val 2 = 0 ∧ b.val 2 = 0 ∧ c.val 2 = 0 ∧
      angle a.val b.val = Real.pi / 3 ∧ angle b.val c.val = Real.pi / 3 ∧
      angle a.val c.val = 2 * Real.pi / 3 ∧ 1 + singlet b c < |singlet a b - singlet a c| :=
  ⟨fun μ _ A B hA hB hA₁ hB₁ ↦ local_bound μ A B hA hB hA₁ hB₁,
   fun _ _ _ ↦ singlet_values, planar_witness⟩

end Bell1964
