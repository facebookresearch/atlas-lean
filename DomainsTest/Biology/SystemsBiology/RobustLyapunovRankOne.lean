/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.SystemsBiology.RobustLyapunovRankOne
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A product-only species distinguishes the two zero sets

In the network `∅ → X`, `X → Y`, the only reaction–reactant pair is `(1, 0)`.
The candidate `(u-v)²` is locally Lipschitz, is nonnegative, vanishes precisely on the
common kernel, and decreases along the one linear system. Nevertheless it vanishes at
strictly positive rates `(1, 1)` where the species current is `(0, 1)`.
-/

@[expose] public section

open MathlibExt.Biology.Dynamics.ComplexBalanced Domains.Biology.SystemsBiology

namespace RobustLyapunovRankOneTest

private def network : ReactionNetwork (Fin 2) (Fin 2) where
  src j i := if j = 1 ∧ i = 0 then 1 else 0
  prod j i := if i = j then 1 else 0

private noncomputable def candidate (r : Fin 2 → ℝ) : ℝ := (r 0 - r 1) ^ 2

private theorem pair_iff (j i : Fin 2) : 0 < network.src j i ↔ j = 1 ∧ i = 0 := by
  by_cases h : j = 1 ∧ i = 0 <;> simp [network, h]

private theorem current_zero (r : Fin 2 → ℝ) : speciesCurrent network r 0 = r 0 - r 1 := by
  simp [speciesCurrent, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, network, sub_eq_add_neg]

private theorem current_one (r : Fin 2 → ℝ) : speciesCurrent network r 1 = r 1 := by
  simp [speciesCurrent, Matrix.mulVec_apply_eq_sum, network]

private theorem common_zero_set (r : Fin 2 → ℝ) : candidate r = 0 ↔
    ∀ j i, 0 < network.src j i → rankOneVelocity network j i r = 0 := by
  rw [forall_rankOneVelocity_eq_zero_iff]
  constructor
  · rintro hz i ⟨j, hj⟩
    obtain ⟨_, rfl⟩ := (pair_iff j i).mp hj
    simpa [candidate, current_zero] using hz
  · intro h
    have h₀ := h 0 ⟨1, (pair_iff 1 0).mpr ⟨rfl, rfl⟩⟩
    simp [candidate, ← current_zero, h₀]

private theorem regular : LocallyLipschitz candidate := by
  apply ContDiff.locallyLipschitz (𝕂 := ℝ)
  exact ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).sub
    (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1)).pow 2

private theorem velocity (r : Fin 2 → ℝ) : rankOneVelocity network 1 0 r 0 = 0 ∧
    rankOneVelocity network 1 0 r 1 = r 0 - r 1 := by
  simp [rankOneVelocity, current_zero]

private theorem along_generator {u v : ℝ → ℝ} {D : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u 0 D t) (hv : HasDerivWithinAt v (u t - v t) D t) :
    HasDerivWithinAt (fun s => (u s - v s) ^ 2) (-2 * (u t - v t) ^ 2) D t := by
  rw [show -2 * (u t - v t) ^ 2 = (2 : ℝ) * (u t - v t) ^ (2 - 1 : ℕ) * (0 - (u t - v t)) by
    ring]
  exact (hu.sub hv).fun_pow 2

private theorem antitone_along_generator {D : Set ℝ} (hD : Convex ℝ D) {u v : ℝ → ℝ}
    (hu : ∀ t ∈ D, HasDerivWithinAt u 0 D t)
    (hv : ∀ t ∈ D, HasDerivWithinAt v (u t - v t) D t) :
    AntitoneOn (fun t => (u t - v t) ^ 2) D := by
  have h t ht := along_generator (hu t ht) (hv t ht)
  apply antitoneOn_of_hasDerivWithinAt_nonpos hD (fun t ht => (h t ht).continuousWithinAt)
      (fun t ht => (h t (interior_subset ht)).mono interior_subset)
  intro t _
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

/-- There is a two-species, two-reaction network with a locally Lipschitz nonnegative
function on real rate space which vanishes precisely on the common kernel and is
nonincreasing on every generator trajectory on every real interval. It vanishes at a
strictly positive rate vector with nonzero species current.
Sources: Counterexample derived here for the zero sets in Definition 1 and Theorem 1 of
Al-Radhawi, Angeli and Sontag (2020), https://doi.org/10.1371/journal.pcbi.1007681. -/
theorem exists_common_not_robust :
    ∃ (N : ReactionNetwork (Fin 2) (Fin 2)) (V : (Fin 2 → ℝ) → ℝ),
      LocallyLipschitz V ∧ (∀ r, 0 ≤ V r) ∧
      (∀ r, V r = 0 ↔ ∀ j i, 0 < N.src j i → rankOneVelocity N j i r = 0) ∧
      (∀ j i, 0 < N.src j i → ∀ (D : Set ℝ), Convex ℝ D → ∀ y : ℝ → Fin 2 → ℝ,
        (∀ t ∈ D, ∀ k, HasDerivWithinAt (fun s => y s k) (rankOneVelocity N j i (y t) k) D t) →
        AntitoneOn (V ∘ y) D) ∧
      ∃ r, (∀ j, 0 < r j) ∧ V r = 0 ∧ speciesCurrent N r ≠ 0 := by
  refine ⟨network, candidate, regular, fun _ => sq_nonneg _, common_zero_set, ?_, ?_⟩
  · intro j i hij D hD y hy
    obtain ⟨rfl, rfl⟩ := (pair_iff j i).mp hij
    apply antitone_along_generator (u := fun t => y t 0) (v := fun t => y t 1) hD
    · intro t ht
      simpa only [(velocity (y t)).1] using hy t ht 0
    · intro t ht
      simpa only [(velocity (y t)).2] using hy t ht 1
  · refine ⟨fun _ => 1, fun _ => zero_lt_one, by simp [candidate], ?_⟩
    intro h
    have he := congrFun h 1
    simp [current_one] at he

end RobustLyapunovRankOneTest
