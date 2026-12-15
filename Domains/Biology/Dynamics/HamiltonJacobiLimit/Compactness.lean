/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Model
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Compactness of asymptotically equicontinuous paths

Draft. A sequence of functions on `[0, T] × ℝ/ℤ`, uniformly bounded, `L`-Lipschitz in space
and `L`-Lipschitz in time up to errors `r j → 0`, has a subsequence converging uniformly to a
continuous function that is bounded by the same bound and `L`-Lipschitz in each variable. The
proof replaces each function by its sup-convolution in time, which is within `r j` and
`L`-Lipschitz in both variables, and applies the Arzelà–Ascoli theorem.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace Compactness

variable {T : ℝ}

/-- The sup-convolution in time `g(t, x) = sup_s (F(s, x) - L |t - s|)`. -/
noncomputable def envelope (L : ℝ) (F : Icc (0 : ℝ) T × Trait → ℝ) (z : Icc (0 : ℝ) T × Trait) :
    ℝ :=
  ⨆ s : Icc (0 : ℝ) T, (F (s, z.2) - L * dist z.1 s)

variable {L M ρ : ℝ} {F : Icc (0 : ℝ) T × Trait → ℝ}

theorem bddAbove_envelope (hL : 0 ≤ L) (hb : ∀ z, |F z| ≤ M) (z : Icc (0 : ℝ) T × Trait) :
    BddAbove (range fun s : Icc (0 : ℝ) T => F (s, z.2) - L * dist z.1 s) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨s, rfl⟩
  have := (abs_le.mp (hb (s, z.2))).2
  have : 0 ≤ L * dist z.1 s := mul_nonneg hL dist_nonneg
  linarith

theorem le_envelope (hL : 0 ≤ L) (hb : ∀ z, |F z| ≤ M) (z : Icc (0 : ℝ) T × Trait) :
    F z ≤ envelope L F z := by
  have := le_ciSup (bddAbove_envelope hL hb z) z.1
  simpa [envelope] using this

theorem envelope_le
    (ht : ∀ s t : Icc (0 : ℝ) T, ∀ x : Trait, |F (t, x) - F (s, x)| ≤ L * dist t s + ρ)
    (z : Icc (0 : ℝ) T × Trait) : envelope L F z ≤ F z + ρ := by
  have hne : Nonempty (Icc (0 : ℝ) T) := ⟨z.1⟩
  refine ciSup_le fun s => ?_
  have h := (abs_le.mp (ht z.1 s z.2)).2
  rw [dist_comm] at h
  change F (s, z.2) - L * dist z.1 s ≤ F (z.1, z.2) + ρ
  linarith

theorem envelope_bound (hL : 0 ≤ L) (hb : ∀ z, |F z| ≤ M) (z : Icc (0 : ℝ) T × Trait) :
    |envelope L F z| ≤ M := by
  have hne : Nonempty (Icc (0 : ℝ) T) := ⟨z.1⟩
  refine abs_le.mpr ⟨?_, ?_⟩
  · have := (abs_le.mp (hb z)).1
    linarith [le_envelope hL hb z]
  · refine ciSup_le fun s => ?_
    have := (abs_le.mp (hb (s, z.2))).2
    have : 0 ≤ L * dist z.1 s := mul_nonneg hL dist_nonneg
    linarith

theorem envelope_lip_time (hL : 0 ≤ L) (hb : ∀ z, |F z| ≤ M) (t t' : Icc (0 : ℝ) T)
    (x : Trait) : envelope L F (t, x) ≤ envelope L F (t', x) + L * dist t t' := by
  have hne : Nonempty (Icc (0 : ℝ) T) := ⟨t⟩
  refine ciSup_le fun s => ?_
  have h1 := le_ciSup (bddAbove_envelope hL hb (t', x)) s
  have h2 : dist t' s ≤ dist t t' + dist t s := by
    have := dist_triangle t' t s
    rw [dist_comm t' t] at this
    exact this
  simp only at h1 ⊢
  unfold envelope
  nlinarith [mul_le_mul_of_nonneg_left h2 hL]

theorem envelope_lip_space (hL : 0 ≤ L) (hb : ∀ z, |F z| ≤ M)
    (hx : ∀ t : Icc (0 : ℝ) T, ∀ x y : Trait, |F (t, x) - F (t, y)| ≤ L * dist x y)
    (t : Icc (0 : ℝ) T) (x y : Trait) :
    envelope L F (t, x) ≤ envelope L F (t, y) + L * dist x y := by
  have hne : Nonempty (Icc (0 : ℝ) T) := ⟨t⟩
  refine ciSup_le fun s => ?_
  have h1 := le_ciSup (bddAbove_envelope hL hb (t, y)) s
  have h2 := (abs_le.mp (hx s x y)).2
  simp only at h1 ⊢
  unfold envelope
  linarith

theorem envelope_lipschitz (hL : 0 ≤ L) (hb : ∀ z, |F z| ≤ M)
    (hx : ∀ t : Icc (0 : ℝ) T, ∀ x y : Trait, |F (t, x) - F (t, y)| ≤ L * dist x y) :
    LipschitzWith ⟨2 * L, by positivity⟩ (envelope L F) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  have hzw1 : dist z.1 w.1 ≤ dist z w := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hzw2 : dist z.2 w.2 ≤ dist z w := by rw [Prod.dist_eq]; exact le_max_right _ _
  have a1 := envelope_lip_time hL hb z.1 w.1 z.2
  have a2 := envelope_lip_space hL hb hx w.1 z.2 w.2
  have b1 := envelope_lip_time hL hb w.1 z.1 w.2
  have b2 := envelope_lip_space hL hb hx z.1 w.2 z.2
  rw [dist_comm] at b1 b2
  rw [Real.dist_eq]
  change |envelope L F (z.1, z.2) - envelope L F (w.1, w.2)| ≤ (2 * L) * dist z w
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hzw1 hL, mul_le_mul_of_nonneg_left hzw2 hL]

/-- **Compactness of asymptotically equicontinuous sequences.** -/
theorem exists_subseq_tendsto (hT : 0 ≤ T) (F : ℕ → Icc (0 : ℝ) T × Trait → ℝ) (hL : 0 ≤ L)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hb : ∀ j z, |F j z| ≤ M)
    (hx : ∀ j, ∀ t : Icc (0 : ℝ) T, ∀ x y : Trait, |F j (t, x) - F j (t, y)| ≤ L * dist x y)
    (ht : ∀ j, ∀ s t : Icc (0 : ℝ) T, ∀ x : Trait,
      |F j (t, x) - F j (s, x)| ≤ L * dist t s + r j) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ g : Icc (0 : ℝ) T × Trait →ᵇ ℝ,
      (∀ ε > 0, ∀ᶠ j in atTop, ∀ z, |F (ψ j) z - g z| < ε) ∧ (∀ z, |g z| ≤ M) ∧
      (∀ t : Icc (0 : ℝ) T, ∀ x y : Trait, |g (t, x) - g (t, y)| ≤ L * dist x y) ∧
      (∀ s t : Icc (0 : ℝ) T, ∀ x : Trait, |g (t, x) - g (s, x)| ≤ L * dist t s) := by
  let gj : ℕ → (Icc (0 : ℝ) T × Trait →ᵇ ℝ) := fun j =>
    BoundedContinuousFunction.mkOfCompact
      ⟨envelope L (F j), (envelope_lipschitz hL (hb j) (hx j)).continuous⟩
  have hgj : ∀ j z, gj j z = envelope L (F j) z := fun j z => rfl
  set A : Set (Icc (0 : ℝ) T × Trait →ᵇ ℝ) := range gj with hA
  have hin : ∀ (f : Icc (0 : ℝ) T × Trait →ᵇ ℝ) (z : Icc (0 : ℝ) T × Trait), f ∈ A →
      f z ∈ Icc (-M) M := by
    rintro f z ⟨j, rfl⟩
    rw [hgj]
    exact abs_le.mp (envelope_bound hL (hb j) z)
  have hH : Equicontinuous ((↑) : A → Icc (0 : ℝ) T × Trait → ℝ) := by
    refine (LipschitzWith.uniformEquicontinuous (fun a : A => ((a : Icc (0 : ℝ) T × Trait →ᵇ ℝ) :
      Icc (0 : ℝ) T × Trait → ℝ)) ⟨2 * L, by positivity⟩ ?_).equicontinuous
    rintro ⟨_, ⟨j, rfl⟩⟩
    exact envelope_lipschitz hL (hb j) (hx j)
  have hcpt := BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc A hin hH
  obtain ⟨g, -, ψ, hψ, hlim⟩ := hcpt.tendsto_subseq (x := gj) (fun j => subset_closure ⟨j, rfl⟩)
  have hrψ : Tendsto (fun j => r (ψ j)) atTop (𝓝 0) := hr.comp hψ.tendsto_atTop
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    have := ht j ⟨0, le_rfl, hT⟩ ⟨0, le_rfl, hT⟩ (0 : Trait)
    simp only [sub_self, abs_zero, dist_self, mul_zero, zero_add] at this
    exact this
  have hconv : ∀ ε > 0, ∀ᶠ j in atTop, ∀ z, |F (ψ j) z - g z| < ε := by
    intro ε hε
    have h1 := (Metric.tendsto_nhds.1 hlim) (ε / 2) (half_pos hε)
    have h2 := (Metric.tendsto_nhds.1 hrψ) (ε / 2) (half_pos hε)
    filter_upwards [h1, h2] with j hj1 hj2 z
    have hd := BoundedContinuousFunction.dist_coe_le_dist (f := gj (ψ j)) (g := g) z
    rw [Real.dist_eq, hgj] at hd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hr0 _)] at hj2
    have hle := le_envelope hL (hb (ψ j)) z
    have hge := envelope_le (ht (ψ j)) z
    rw [abs_lt] at ⊢
    have := abs_le.mp hd
    constructor <;> nlinarith [abs_le.mp (le_of_lt (lt_of_le_of_lt hd hj1))]
  refine ⟨ψ, hψ, g, hconv, ?_, ?_, ?_⟩
  · intro z
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨j, hj⟩ := (hconv ε hε).exists
    have := hb (ψ j) z
    have h := hj z
    rw [abs_lt] at h
    rw [abs_le] at this
    rw [abs_lt]
    constructor <;> linarith
  · intro t x y
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨j, hj⟩ := (hconv (ε / 2) (half_pos hε)).exists
    have h1 := hj (t, x)
    have h2 := hj (t, y)
    have h3 := hx (ψ j) t x y
    rw [abs_lt] at h1 h2
    rw [abs_le] at h3
    rw [abs_lt]
    constructor <;> linarith
  · intro s t x
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨j, hj1, hj2⟩ := ((hconv (ε / 3) (by positivity)).and
      ((Metric.tendsto_nhds.1 hrψ) (ε / 3) (by positivity))).exists
    have h1 := hj1 (t, x)
    have h2 := hj1 (s, x)
    have h3 := ht (ψ j) s t x
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hr0 _)] at hj2
    rw [abs_lt] at h1 h2
    rw [abs_le] at h3
    rw [abs_lt]
    constructor <;> linarith

end Compactness

end WantedExt.Biology.HamiltonJacobiLimitWanted
