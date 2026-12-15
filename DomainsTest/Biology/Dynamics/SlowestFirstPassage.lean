/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.SlowestFirstPassage.Theorem

/-!
# Tests for the definitions of the slowest first-passage limit theorem

Order statistics of a three-point sample, the logarithmic arrival variable, the reference
centering for `p = 0`, the lower Lambert branch at its branch point, and the running maximum,
its increments and the bounded-partial-sum Poisson probability in small cases.
-/

namespace DomainsTest.Biology.Dynamics.SlowestFirstPassage

open WantedExt.Biology.SlowestFirstPassageWanted Real

-- The descending merge sort of `[2, 5, 3]` is `[5, 3, 2]`.
private lemma sorted_eq :
    ([2, 5, 3] : List ℝ).mergeSort (fun x y => decide (y ≤ x)) = [5, 3, 2] := by
  have hp : List.Perm (([2, 5, 3] : List ℝ).mergeSort (fun x y => decide (y ≤ x)))
      [5, 3, 2] := by
    refine (List.mergeSort_perm _ _).trans ?_
    exact (List.Perm.swap 5 2 [3]).trans (List.Perm.cons 5 (List.Perm.swap 3 2 []))
  have h1 := List.pairwise_mergeSort (le := fun x y : ℝ => decide (y ≤ x))
    (by intro a b c hab hbc; simp at *; linarith) (by intro a b; simp; exact le_total b a)
    ([2, 5, 3] : List ℝ)
  have h1' : (([2, 5, 3] : List ℝ).mergeSort (fun x y => decide (y ≤ x))).Pairwise
      (fun x y : ℝ => y ≤ x) := h1.imp (by intro a b h; simpa using h)
  have h2 : ([5, 3, 2] : List ℝ).Pairwise (fun x y : ℝ => y ≤ x) := by
    simp; norm_num
  have : Std.Antisymm (fun x y : ℝ => y ≤ x) := ⟨fun a b h1 h2 => le_antisymm h2 h1⟩
  exact List.Perm.eq_of_pairwise' h1' h2 hp

-- Observations `τ 0 = 2`, `τ 1 = 5`, `τ 2 = 3`.
private def τ₃ : ℕ → Unit → ℝ := fun i _ => if i = 0 then 2 else if i = 1 then 5 else 3

private lemma sample_eq : (List.range 3).map (fun i => τ₃ i ()) = [2, 5, 3] := by
  simp [τ₃, List.range_succ]

-- The slowest is `5`, the second slowest `3`, the third slowest `2`.
example : slowestOrderStatistic τ₃ 0 3 () = 5 := by
  simp [slowestOrderStatistic, sample_eq, sorted_eq]

example : slowestOrderStatistic τ₃ 1 3 () = 3 := by
  simp [slowestOrderStatistic, sample_eq, sorted_eq]

example : slowestOrderStatistic τ₃ 2 3 () = 2 := by
  simp [slowestOrderStatistic, sample_eq, sorted_eq]

-- Indices past the sample give `0`.
example : slowestOrderStatistic τ₃ 3 3 () = 0 := by
  simp [slowestOrderStatistic, sample_eq, sorted_eq]

-- With only the first observation, the slowest is that observation.
example : slowestOrderStatistic τ₃ 0 1 () = 2 := by
  simp [slowestOrderStatistic, τ₃]

-- `logArrival` is minus the logarithm of the partial sum: `-log (1 + 1) = -log 2`.
example : logArrival (fun _ _ => (1 : ℝ)) 1 () = -log 2 := by
  norm_num [logArrival, Finset.sum_range_succ]

-- For `p = 0` the reference centering is `log (A N)`.
example (A : ℝ) (N : ℕ) : referenceCenter A 0 N = log (A * N) := by
  simp [referenceCenter]

-- The lower Lambert branch is `0` off `[-exp (-1), 0)`.
example : lowerLambertW 1 = 0 := by
  simp [lowerLambertW]

-- The running maximum of `(1, 3, 2)` at indices `0` and `2`.
private def e₃ : Fin 3 → ℝ := ![1, 3, 2]

example : runningMax e₃ 0 = 1 := by
  refine le_antisymm (Finset.sup'_le _ _ fun b hb => ?_) ?_
  · have : b = 0 := by simpa using hb
    subst this
    norm_num [e₃]
  · exact le_trans (by norm_num [e₃]) (Finset.le_sup' e₃ (b := 0) (by simp))

example : runningMax e₃ 2 = 3 := by
  refine le_antisymm (Finset.sup'_le _ _ fun b _ => ?_) ?_
  · fin_cases b <;> norm_num [e₃]
  · exact le_trans (by norm_num [e₃]) (Finset.le_sup' e₃ (b := 1) (by simp))

-- For one count (`k = 0`) only `n = 0` is allowed: the probability is `exp (-c)`.
example (c : ℝ) : poissonCountProb 0 (fun _ => c) = exp (-c) := by
  unfold poissonCountProb poissonIncrement runningMax
  simp

end DomainsTest.Biology.Dynamics.SlowestFirstPassage
