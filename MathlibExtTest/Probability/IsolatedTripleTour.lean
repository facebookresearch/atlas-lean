/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.IsolatedTripleTour
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open MathlibExt.Probability.BeardwoodHaltonHammersleyConstantWanted

-- The empty family recovers the uncorrected two-neighbor estimate.
example {n : ℕ} (hn : 3 ≤ n) (x : Fin n → PlanarPoint) (a b : Fin n → ℝ)
    (hab : ∀ i, a i ≤ b i) (ha : ∀ i j, j ≠ i → a i ≤ dist (x i) (x j))
    (hp : ∀ i j k, j ≠ i → k ≠ i → j ≠ k →
      a i + b i ≤ dist (x i) (x j) + dist (x i) (x k)) :
    (∑ i, (a i + b i)) / 2 ≤ shortestTourLength x := by
  simpa using shortestTourLength_lower_of_clusters hn x a b hab ha hp
    (fun _ : Empty => ∅) (fun _ => 0) (fun k => k.elim) (fun k => k.elim)
    (fun k => k.elim) (fun k => k.elim) (fun k => k.elim)

-- Two disjoint triples of coincident points. Every local nearest-neighbor cost is
-- zero. Both inter-cluster edges must still be paid, and the identity tour is optimal.
private def block (k : Fin 2) : Finset (Fin 6) := if k = 0 then {0, 1, 2} else {3, 4, 5}

private noncomputable def sample (p q : PlanarPoint) (i : Fin 6) :=
  if i ∈ block 0 then p else q

private theorem separated (p q : PlanarPoint) (k : Fin 2) (i j : Fin 6)
    (hi : i ∈ block k) (hj : j ∉ block k) :
    dist p q ≤ dist (sample p q i) (sample p q j) := by
  fin_cases k
  · change i ∈ block 0 at hi
    change j ∉ block 0 at hj
    simp [sample, hi, hj]
  · have he : ∀ z : Fin 6, z ∈ block 1 ↔ z ∉ block 0 := by decide
    have hi' := (he i).mp hi
    have hj' := not_not.mp (mt (he j).mpr hj)
    simp [sample, hi', hj', dist_comm]

example (p q : PlanarPoint) : shortestTourLength (sample p q) = 2 * dist p q := by
  have hc : ∀ k, (block k).card = 3 := by decide
  have hd : Pairwise (Function.onFun Disjoint block) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  apply le_antisymm
  · refine le_trans (Finset.inf'_le _ (Finset.mem_univ (Equiv.refl (Fin 6)))) ?_
    norm_num [tourLength, Fin.sum_univ_succ, cyclicNext, sample, block, dist_comm, two_mul]
  · simpa [Fin.sum_univ_two, two_mul, dist_nonneg] using
      isolatedTripleTour_lower (by decide : 4 ≤ 6) (sample p q) (fun _ => 0) (fun _ => 0)
        (fun _ => le_rfl) (fun _ _ _ => dist_nonneg)
        (fun _ _ _ _ _ _ => add_le_add dist_nonneg dist_nonneg) block hd hc (fun _ => 0)
        (fun _ => dist p q) (fun _ _ _ => le_rfl) (separated p q)
