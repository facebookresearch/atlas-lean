/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.CommaSequenceGraphs
import Mathlib.Data.Nat.Digits.Defs

/-!
# Consequences of the unique base-three comma-child path

The tests derive unboundedness and uniqueness of a continuation after four steps.

## References

* Éric Angelini, Michael S. Branicky, Giovanni Resta, N. J. A. Sloane, and David W. Wilson,
  *The Comma Sequence: A Simple Sequence with Bizarre Properties*, The Fibonacci Quarterly
  62 (2024), no. 3, Theorem 10.1 (`fq-2024-sloane05302024-thm-10.1`).
-/

namespace MathlibExtTest.NumberTheory.Digits.CommaSequenceGraphs

open MetaMathlibExt

private theorem unbounded_path :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧
      (∀ i, ∃ y : Fin 3, IsCommaCandidate 3 (a i) y ∧
        a (i + 1) = a i + 3 * (a i % 3) + y.val) ∧
      ∀ N, ∃ i, N < a i := by
  obtain ⟨a, ha, _⟩ := existsUnique_commaChild_path_base_three
  have hs : StrictMono a := strictMono_nat_of_lt_succ fun i => by
    obtain ⟨y, hy, hm⟩ := ha.2 i
    have hypos : 0 < y.val := hy.2 ▸ Nat.div_pos
      (Nat.pow_log_le_self 3 hy.1.ne') (Nat.pow_pos (by decide))
    omega
  refine ⟨a, ha.1, ha.2, fun N => ⟨N, ?_⟩⟩
  have hg := hs.add_le_nat N 0
  have h : N + 1 ≤ a N := by simpa [ha.1] using hg
  omega

private theorem tail_unique_after_four (a c d : ℕ → ℕ)
    (ha : a 0 = 1 ∧ ∀ i, ∃ y : Fin 3, IsCommaCandidate 3 (a i) y ∧
      a (i + 1) = a i + 3 * (a i % 3) + y.val)
    (hc : c 0 = a 4 ∧ ∀ i, ∃ y : Fin 3, IsCommaCandidate 3 (c i) y ∧
      c (i + 1) = c i + 3 * (c i % 3) + y.val)
    (hd : d 0 = a 4 ∧ ∀ i, ∃ y : Fin 3, IsCommaCandidate 3 (d i) y ∧
      d (i + 1) = d i + 3 * (d i % 3) + y.val) : c = d := by
  let extend (t : ℕ → ℕ) (i : ℕ) := if i < 4 then a i else t (i - 4)
  have he (t : ℕ → ℕ)
      (ht : t 0 = a 4 ∧ ∀ i, ∃ y : Fin 3, IsCommaCandidate 3 (t i) y ∧
        t (i + 1) = t i + 3 * (t i % 3) + y.val) :
      extend t 0 = 1 ∧ ∀ i, ∃ y : Fin 3, IsCommaCandidate 3 (extend t i) y ∧
        extend t (i + 1) = extend t i + 3 * (extend t i % 3) + y.val := by
    refine ⟨by simpa [extend] using ha.1, fun i => ?_⟩
    by_cases hi : i < 4
    · by_cases hi' : i + 1 < 4
      · simpa [extend, hi, hi'] using ha.2 i
      · have hi3 : i = 3 := by omega
        subst i
        simpa [extend, ht.1] using ha.2 3
    · have hi' : ¬ i + 1 < 4 := by omega
      have hsub : i + 1 - 4 = (i - 4) + 1 := by omega
      simpa [extend, hi, hi', hsub] using ht.2 (i - 4)
  obtain ⟨b, _, hb⟩ := existsUnique_commaChild_path_base_three
  have heq : extend c = extend d := (hb _ (he c hc)).trans (hb _ (he d hd)).symm
  funext i
  have h := congrFun heq (i + 4)
  simpa [extend] using h

end MathlibExtTest.NumberTheory.Digits.CommaSequenceGraphs
