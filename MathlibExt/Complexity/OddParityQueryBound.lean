/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathlibExt.Complexity.ParityTesting

open Finset
open scoped BigOperators

open Convexity

/-- **Odd parity cannot be tested one-sidedly with fewer than $n$ queries.** Let a randomized
nonadaptive tester inspect $q<n$ bits of an $n$-bit word. Its query positions and decision rule
may depend on its random seed. If every word of odd parity has rejection probability zero, then
every word has rejection probability zero. Repeated positions and zero queries are allowed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §7.2, Example 7.12, p. 179, states the $n$-query lower bound. Exercise
7.5, p. 196, asks for acceptance on every input for an $(n-1)$-query tester with perfect
completeness on odd inputs. The finite-support nonadaptive version for any $q<n$, allowing
repeated queries, is proved here. -/
theorem perfect_completeness_forces_acceptance {n q : ℕ} (hq : q < n) {R : Type*}
    (P : StdSimplex ℝ R) (query : R → Fin q → Fin n) (accept : R → (Fin q → ZMod 2) → Bool) :
    let fail := fun (x : Fin n → ZMod 2) => P.weights.sum fun r w =>
      if accept r (x ∘ query r) then 0 else w
    (∀ x, (∑ i, x i) = 1 → fail x = 0) → ∀ x, fail x = 0 := by
  classical
  intro fail complete x
  have onOdd (r) (hr : r ∈ P.weights.support) (v) (hv : ∑ i, v i = 1) :
      accept r (v ∘ query r) = true := by
    by_contra h
    have nn (s : R) : 0 ≤ (if accept s (v ∘ query s) then 0 else P.weights s) := by
      split <;> simp [P.weights_nonneg]
    have le := single_le_sum (fun s _ => nn s) hr
    change (if accept r (v ∘ query r) then 0 else P.weights r) ≤ fail v at le
    simp only [h, ite_false, complete v hv] at le
    exact (Finsupp.mem_support_iff.mp hr) (le_antisymm le (P.weights_nonneg r))
  apply sum_eq_zero
  intro r hr
  let seen := univ.image (query r)
  have lt : seen.card < n := (card_image_le.trans_eq (by simp)).trans_lt hq
  obtain ⟨j, hj⟩ : ∃ j : Fin n, j ∉ seen := by
    by_contra! allSeen
    have eq := eq_univ_of_forall allSeen
    simp [eq] at lt
  let v := x + Pi.single j (1 - ∑ i, x i)
  have odds : (∑ i, v i) = 1 := by simp [v, Pi.add_apply, sum_add_distrib, Pi.single_apply]
  have same : v ∘ query r = x ∘ query r := by
    funext i
    have ne : query r i ≠ j := fun h => hj (h ▸ mem_image_of_mem _ (mem_univ i))
    simp [v, Function.comp_apply, Pi.single_eq_of_ne ne]
  have yes := onOdd r hr v odds
  rw [same] at yes
  simp [yes]

end MathlibExt.Complexity.ParityTesting
