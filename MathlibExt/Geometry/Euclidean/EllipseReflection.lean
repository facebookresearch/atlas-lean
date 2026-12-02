/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reflection at an ellipse

The focal distance sum is strictly differentiable off the foci. Its derivative at an ellipse
point is the negative of the sum of the two unit focal directions, paired with the displacement.
The strict separation of the foci makes this normal nonzero.

See S. L. Loney, *The Elements of Coordinate Geometry*, Arts. 149 and 270(a), and
K. S. Kedlaya, *Geometry Unbound*, §11.3, Problem 1.
-/

public section

open Filter NormedSpace Set
open scoped RealInnerProductSpace Topology

namespace EuclideanGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma focal_normal_nonzero {f₁ f₂ p : V} {a : ℝ}
    (hsep : dist f₁ f₂ < 2 * a) (hp : dist p f₁ + dist p f₂ = 2 * a)
    (hp₁ : p ≠ f₁) : normalize (f₁ - p) + normalize (f₂ - p) ≠ 0 := by
  intro hn
  let u := normalize (f₁ - p)
  let v := normalize (f₂ - p)
  change u + v = 0 at hn
  have huv : v = -u := eq_neg_of_add_eq_zero_right hn
  have hu : ‖u‖ = 1 := norm_normalize (sub_ne_zero.mpr hp₁.symm)
  have h₁ : ‖f₁ - p‖ • u = f₁ - p := norm_smul_normalize _
  have h₂ : ‖f₂ - p‖ • v = f₂ - p := norm_smul_normalize _
  have hvsub : f₁ - f₂ = (‖f₁ - p‖ + ‖f₂ - p‖) • u := calc
    f₁ - f₂ = (f₁ - p) - (f₂ - p) := (sub_sub_sub_cancel_right f₁ f₂ p).symm
    _ = ‖f₁ - p‖ • u - ‖f₂ - p‖ • v := congrArg₂ (· - ·) h₁.symm h₂.symm
    _ = _ := by rw [huv, smul_neg, sub_neg_eq_add, add_smul]
  have hn' : ‖f₁ - p‖ + ‖f₂ - p‖ = 2 * a := by
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm f₁ p, dist_comm f₂ p]
    exact hp
  rw [dist_eq_norm, hvsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hu,
    mul_one, hn'] at hsep
  exact (lt_irrefl _ hsep)

private lemma strict_derivative_norm_sub {p f : V} (h : p ≠ f) :
    HasStrictFDerivAt (fun x : V ↦ ‖x - f‖) (innerSL ℝ (normalize (p - f))) p := by
  have hl : HasStrictFDerivAt (fun x : V ↦ x - f) (ContinuousLinearMap.id ℝ V) p :=
    (hasStrictFDerivAt_id p).sub_const f
  have hn : ‖p - f‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hs := (hasStrictFDerivAt_norm_sq (p - f)).comp p hl
  have hsq := (Real.hasStrictDerivAt_sqrt (pow_ne_zero 2 hn)).comp_hasStrictFDerivAt p hs
  convert hsq using 1
  · ext x
    simp only [Function.comp_apply, Real.sqrt_sq, norm_nonneg]
  · ext x
    simp only [NormedSpace.normalize, map_smul, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Real.sqrt_sq, norm_nonneg,
      smul_eq_mul]
    field_simp [hn]
    rw [two_nsmul]
    ring

private lemma focal_derivative {f₁ f₂ p : V} (hp₁ : p ≠ f₁) (hp₂ : p ≠ f₂) :
    HasStrictFDerivAt (fun x : V ↦ dist x f₁ + dist x f₂)
      (innerSL ℝ (-(normalize (f₁ - p) + normalize (f₂ - p)))) p := by
  have h₁ := strict_derivative_norm_sub hp₁
  have h₂ := strict_derivative_norm_sub hp₂
  simp only [dist_eq_norm]
  rw [show p - f₁ = -(f₁ - p) by abel, normalize_neg] at h₁
  rw [show p - f₂ = -(f₂ - p) by abel, normalize_neg] at h₂
  have he := h₁.add h₂
  rw [neg_add, map_add]
  exact he

private lemma reflected_unit {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hn : u + v ≠ 0) :
    -u - (2 * ⟪-u, u + v⟫ / ‖u + v‖ ^ 2) • (u + v) = v := by
  have hsq := norm_add_sq_real u v
  rw [hu, hv] at hsq
  have ht : (2 * ⟪-u, u + v⟫ / ‖u + v‖ ^ 2) = -1 := by
    rw [div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)), inner_neg_left, inner_add_right,
      real_inner_self_eq_norm_sq, hu]
    linarith
  rw [ht, neg_one_smul, sub_neg_eq_add]
  abel

private lemma exists_focal_chart [CompleteSpace V] {p : V} {f : V → ℝ} {n : V}
    (hn : n ≠ 0) (hd : HasStrictFDerivAt f (innerSL ℝ (-n)) p) :
    let L := innerSL ℝ (-n)
    ∃ φ : L.ker → V, φ 0 = p ∧ HasStrictFDerivAt φ L.ker.subtypeL 0 ∧
      ∀ᶠ z in 𝓝 0, f (φ z) = f p := by
  let L := innerSL ℝ (-n)
  have hL : L (-n) ≠ 0 := by
    change ⟪-n, -n⟫ ≠ 0
    exact inner_self_ne_zero.mpr (neg_ne_zero.mpr hn)
  have htop : L.range = ⊤ := by
    apply top_unique
    intro y _
    refine ⟨(y / L (-n)) • (-n), ?_⟩
    rw [map_smul, smul_eq_mul]
    change y / L (-n) * L (-n) = y
    exact div_mul_cancel₀ y hL
  refine ⟨hd.implicitFunction f L htop (f p), hd.implicitFunction_apply_image htop,
    hd.to_implicitFunction htop, ?_⟩
  have ht : Tendsto (fun z : L.ker ↦ (f p, z)) (𝓝 0) (𝓝 (f p, 0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ht.eventually (hd.map_implicitFunction_eq htop)

/-- **Reflection property of an ellipse.** In a complete real inner product space, suppose
`dist f₁ f₂ < 2 * a` and `dist p f₁ + dist p f₂ = 2 * a`. Then `p` is neither focus, and the
inward unit vectors `u = normalize (f₁ - p)` and `v = normalize (f₂ - p)` have nonzero sum.
The tangent through `p` is perpendicular to `n = u + v`: along the ellipse, the normal component
`|⟪n, q - p⟫|` is eventually at most `ε * ‖q - p‖` for every `ε > 0`. Conversely, there is
an ellipse chart through `p` whose derivative at zero is the inclusion of the kernel of
`z ↦ ⟪-n, z⟫`, so all those tangent directions are realized. In the plane this hyperplane
through `p` is a line. Each tangent direction `z` makes the same angle with `u` as its opposite
`-z` does with `v`. The reflection of the incoming unit direction `-u` across the tangent,
computed by subtracting twice its normal projection, is `v`. -/
lemma ellipse_reflection_property [CompleteSpace V] {f₁ f₂ p : V} {a : ℝ}
    (hsep : dist f₁ f₂ < 2 * a) (hp : dist p f₁ + dist p f₂ = 2 * a) :
    let f : V → ℝ := fun x ↦ dist x f₁ + dist x f₂
    let u := normalize (f₁ - p)
    let v := normalize (f₂ - p)
    let n := u + v
    let L := innerSL ℝ (-n)
    p ≠ f₁ ∧ p ≠ f₂ ∧ n ≠ 0 ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ q in 𝓝[{x | f x = 2 * a}] p,
        |⟪n, q - p⟫| ≤ ε * ‖q - p‖) ∧
      (∃ φ : L.ker → V, φ 0 = p ∧ HasStrictFDerivAt φ L.ker.subtypeL 0 ∧
        ∀ᶠ z in 𝓝 0, f (φ z) = 2 * a) ∧
      (∀ z : V, ⟪n, z⟫ = 0 →
        InnerProductGeometry.angle z u = InnerProductGeometry.angle (-z) v) ∧
      -u - (2 * ⟪-u, n⟫ / ‖n‖ ^ 2) • n = v := by
  let f : V → ℝ := fun x ↦ dist x f₁ + dist x f₂
  let u := normalize (f₁ - p)
  let v := normalize (f₂ - p)
  let n := u + v
  let L := innerSL ℝ (-n)
  change f p = 2 * a at hp
  have hp₁ : p ≠ f₁ := by
    rintro rfl
    apply hsep.ne
    simpa only [f, dist_self, zero_add] using hp
  have hp₂ : p ≠ f₂ := by
    rintro rfl
    apply hsep.ne
    rw [dist_comm f₁ p]
    simpa only [f, dist_self, add_zero] using hp
  have hn : n ≠ 0 := focal_normal_nonzero hsep hp hp₁
  have hd : HasStrictFDerivAt f L p := focal_derivative hp₁ hp₂
  have hu : ‖u‖ = 1 := norm_normalize (sub_ne_zero.mpr hp₁.symm)
  have hv : ‖v‖ = 1 := norm_normalize (sub_ne_zero.mpr hp₂.symm)
  refine ⟨hp₁, hp₂, hn, ?_, ?_, ?_, reflected_unit hu hv hn⟩
  · intro ε hε
    have h := (Asymptotics.isLittleO_iff.mp hd.hasFDerivAt.isLittleO hε).filter_mono
      (nhdsWithin_le_nhds : 𝓝[{x | f x = 2 * a}] p ≤ 𝓝 p)
    filter_upwards [h, self_mem_nhdsWithin] with q hq hmem
    change f q = 2 * a at hmem
    change ‖f q - f p - ⟪-n, q - p⟫‖ ≤ ε * ‖q - p‖ at hq
    simpa only [hmem, hp, sub_self, zero_sub, inner_neg_left, neg_neg, Real.norm_eq_abs] using hq
  · obtain ⟨φ, hφ₀, hφd, hφ⟩ := exists_focal_chart hn hd
    exact ⟨φ, hφ₀, hφd, hp ▸ hφ⟩
  · intro z hz
    have he : ⟪z, u⟫ = -⟪z, v⟫ := by
      rw [real_inner_comm] at hz
      change ⟪z, u + v⟫ = 0 at hz
      rw [inner_add_right] at hz
      linarith
    unfold InnerProductGeometry.angle
    rw [hu, hv, norm_neg, inner_neg_left, he]

end EuclideanGeometry
