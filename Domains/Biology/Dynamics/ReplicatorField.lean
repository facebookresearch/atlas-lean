/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Replicator
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique

/-!
# The replicator field: local defect, uniqueness and restarts

For a fitness function `f : (ι → ℝ) → ι → ℝ` on a finite type `ι`, `field f x` is the vector
`(x_i (f_i(x) - f̄(x)))_i`, where `f̄(x) = ∑ i, x i * f x i` is `meanFitness`. It is the
right-hand side of the replicator equation `MathlibExt.Biology.Dynamics.Replicator.IsSolution`,
here as a map on `ι → ℝ` with the sup norm. The simplex is the set of `p` with `0 ≤ p i` for all
`i` and `∑ i, p i = 1`.

## Main results

* `isSolution_iff_hasDerivAt_field`: `IsSolution f x` holds iff for every `i` and every `t ≥ 0`
  the coordinate `s ↦ x s i` has derivative `field f (x t) i` at `t`;
  `hasDerivAt_field_of_isSolution`: then `x` has derivative `field f (x t)` at every `t ≥ 0`.
* `norm_sub_sub_smul_field_le_of_isSolution`: let `0 ≤ K`, let the field be bounded by `M` and
  `K`-Lipschitz in the sup norm on the simplex, and let `x` solve the replicator equation with
  `x s` in the simplex for `s ∈ [t, t + h]`, where `0 ≤ t` and `0 ≤ h`. Then
  `‖x (t + h) - x t - h • field f (x t)‖ ≤ K M h²`.
* `eq_of_isSolution_of_lipschitzOnWith`: for continuous `f` whose field is Lipschitz on the
  simplex, two solutions with the same initial state, in the simplex, agree at every `T ≥ 0`.
* `isSolution_comp_add_const`: if `x` solves the replicator equation and `0 ≤ s`, then
  `t ↦ x (t + s)` solves it.
-/

@[expose] public section

open Set Finset NNReal

namespace Domains.Biology.Dynamics.ReplicatorField

open MathlibExt.Biology.Dynamics.Replicator

variable {ι : Type*} [Fintype ι]

/-- **The replicator field.** For a fitness function `f` and a state `p`, `field f p` is the
vector with coordinates `p_i (f_i(p) - ∑ j, p_j f_j(p))`. -/
def field (f : (ι → ℝ) → ι → ℝ) (p : ι → ℝ) : ι → ℝ :=
  fun i => p i * (f p i - meanFitness f p)

/-- **`IsSolution` through the field.** `x` solves the replicator equation for `f` iff for every
strategy `i` and every time `t ≥ 0`, the coordinate `s ↦ x s i` has derivative `field f (x t) i`
at `t`. -/
theorem isSolution_iff_hasDerivAt_field {f : (ι → ℝ) → ι → ℝ} {x : ℝ → ι → ℝ} :
    IsSolution f x ↔ ∀ i t, 0 ≤ t → HasDerivAt (fun s => x s i) (field f (x t) i) t :=
  ⟨fun h => h.hasDerivAt, fun h => ⟨h⟩⟩

/-- **Velocity of a solution.** If `x` solves the replicator equation for `f`, then for every
`t ≥ 0` the curve `x : ℝ → ι → ℝ` has derivative `field f (x t)` at `t`. -/
theorem hasDerivAt_field_of_isSolution {f : (ι → ℝ) → ι → ℝ} {x : ℝ → ι → ℝ}
    (h : IsSolution f x) {t : ℝ} (ht : 0 ≤ t) : HasDerivAt x (field f (x t)) t :=
  hasDerivAt_pi.2 fun i => h.hasDerivAt i t ht

/-- **Local Euler defect of a solution.** Let `0 ≤ K`, and suppose `‖field f p‖ ≤ M` and
`‖field f p - field f q‖ ≤ K ‖p - q‖` for all `p, q` in the simplex (sup norm). If `x` solves
the replicator equation for `f`, `0 ≤ t`, `0 ≤ h` and `x s` lies in the simplex for every
`s ∈ [t, t + h]`, then `‖x (t + h) - x t - h • field f (x t)‖ ≤ K M h²`. -/
theorem norm_sub_sub_smul_field_le_of_isSolution {f : (ι → ℝ) → ι → ℝ}
    {x : ℝ → ι → ℝ} (hx : IsSolution f x) {K M : ℝ} (hK : 0 ≤ K)
    (hM : ∀ p : ι → ℝ, ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) → ‖field f p‖ ≤ M)
    (hL : ∀ p : ι → ℝ, ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) →
      ∀ q : ι → ℝ, ((∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1) →
      ‖field f p - field f q‖ ≤ K * ‖p - q‖)
    {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h)
    (hS : ∀ s ∈ Icc t (t + h), (∀ i, 0 ≤ x s i) ∧ ∑ i, x s i = 1) :
        ‖x (t + h) - x t - h • field f (x t)‖ ≤ K * M * h ^ 2 := by
  have hts : t ≤ t + h := le_add_of_nonneg_right hh
  have hder : ∀ s ∈ Icc t (t + h), HasDerivAt x (field f (x s)) s := fun s hs =>
    hasDerivAt_field_of_isSolution hx (ht.trans hs.1)
  have hlip : ∀ s ∈ Icc t (t + h), ‖x s - x t‖ ≤ M * (s - t) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun s hs => (hder s hs).hasDerivWithinAt)
      fun s hs => hM _ (hS s (Ico_subset_Icc_self hs))
  let G : ℝ → ι → ℝ := fun s => x s - x t - (s - t) • field f (x t)
  have hG : ∀ s ∈ Icc t (t + h), HasDerivWithinAt G (field f (x s) - field f (x t)) (Icc t (t + h))
      s := fun s hs => by
    have := ((hder s hs).sub_const (x t)).fun_sub
      (((hasDerivAt_id' s).sub_const t).smul_const (field f (x t)))
    rw [one_smul] at this
    exact this.hasDerivWithinAt
  have hbound : ∀ s ∈ Ico t (t + h), ‖field f (x s) - field f (x t)‖ ≤ K * (M * h) := by
    intro s hs
    have hsI := Ico_subset_Icc_self hs
    calc ‖field f (x s) - field f (x t)‖ ≤ K * ‖x s - x t‖ :=
          hL _ (hS s hsI) _ (hS t ⟨le_rfl, hts⟩)
      _ ≤ K * (M * h) := by
          refine mul_le_mul_of_nonneg_left ((hlip s hsI).trans ?_) hK
          have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hS t ⟨le_rfl, hts⟩))
          exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) hM0
  have := norm_image_sub_le_of_norm_deriv_le_segment' hG hbound (t + h) ⟨hts, le_rfl⟩
  simp only [G, sub_self, zero_smul, sub_zero, add_sub_cancel_left] at this
  calc ‖x (t + h) - x t - h • field f (x t)‖ ≤ K * (M * h) * h := this
    _ = K * M * h ^ 2 := by ring

/-- **Uniqueness on the simplex.** Let `f` be continuous with `field f` `K`-Lipschitz on the
simplex. If `x` and `y` solve the replicator equation for `f`, `x 0 = y 0` and `x 0` lies in the
simplex, then `x T = y T` for every `T ≥ 0`. -/
theorem eq_of_isSolution_of_lipschitzOnWith {f : (ι → ℝ) → ι → ℝ} (hf : Continuous f)
    {K : ℝ≥0} (hK : LipschitzOnWith K (field f) {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1})
    {x y : ℝ → ι → ℝ} (hx : IsSolution f x) (hy : IsSolution f y)
    (hx0 : (∀ i, 0 ≤ x 0 i) ∧ ∑ i, x 0 i = 1) (h0 : x 0 = y 0) {T : ℝ} (hT : 0 ≤ T) :
    x T = y T := by
  have hy0 : (∀ i, 0 ≤ y 0 i) ∧ ∑ i, y 0 i = 1 := h0 ▸ hx0
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => field f)
    (s := fun _ => {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}) (K := K) (a := 0) (b := T)
    (fun _ _ => hK)
    (fun t ht => (hasDerivAt_field_of_isSolution hx ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hasDerivAt_field_of_isSolution hx ht.1).hasDerivWithinAt)
    (fun t ht => hx.mem_simplex hf hx0.1 hx0.2 ht.1)
    (fun t ht => (hasDerivAt_field_of_isSolution hy ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hasDerivAt_field_of_isSolution hy ht.1).hasDerivWithinAt)
    (fun t ht => hy.mem_simplex hf hy0.1 hy0.2 ht.1) h0 ⟨hT, le_rfl⟩

/-- **Restart.** If `x` solves the replicator equation for `f` and `0 ≤ s`, then `t ↦ x (t + s)`
solves it too. -/
theorem isSolution_comp_add_const {f : (ι → ℝ) → ι → ℝ} {x : ℝ → ι → ℝ}
    (hx : IsSolution f x) {s : ℝ} (hs : 0 ≤ s) : IsSolution f fun t => x (t + s) :=
  ⟨fun i t ht => HasDerivAt.comp_add_const t s (hx.hasDerivAt i (t + s) (add_nonneg ht hs))⟩

end Domains.Biology.Dynamics.ReplicatorField
