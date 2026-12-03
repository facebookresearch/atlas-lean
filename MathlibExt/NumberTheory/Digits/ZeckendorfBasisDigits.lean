/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.ZeckendorfSubcollection
import Mathlib.Data.Finsupp.Lex
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Interval.Set.Nat

/-!
# Basis-digit Zeckendorf collection

The collection consisting of zero and all basis digits is a Zeckendorf collection. Its first step
adds the first basis digit; each subsequent step replaces the current digit with the next one.

## References

* Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
  Definitions 3 and 6–9 (pp. 7–8).
  <https://math.colgate.edu/~integers/z25/z25.pdf>
-/

namespace MetaMathlibExt

open Finsupp

public section

/-- **Evaluation of a single digit.** A coefficient function supported at a single index `i`,
with coefficient `a` there, evaluates to `a * H i` at the weights `H`. -/
public theorem zeckendorfEval_single (H : ℕ → ℕ) (i a : ℕ) :
    zeckendorfEval H (single i a) = a * H i := by
  simp [zeckendorfEval]

/-- **Order of basis digits.** The ascending lexicographic comparison of two basis digits is
the comparison of their indices. -/
public theorem ascLexLT_single_one_iff (i j : ℕ) :
    AscLexLT (single i 1) (single j 1) ↔ i < j := by
  simpa only [AscLexLT, Colex.lt_iff, ofColex_toColex, and_comm] using
    (Colex.single_lt_iff (a := i) (b := j))

private noncomputable def basisAt (n : ℕ) : ℕ →₀ ℕ := n.casesOn 0 (single · 1)

private theorem ascLexLT_basisAt_iff (i j : ℕ) :
    AscLexLT (basisAt i) (basisAt j) ↔ i < j := by
  cases j with
  | zero => simp [basisAt, AscLexLT]
  | succ j =>
    cases i with
    | zero =>
      refine ⟨fun _ => Nat.succ_pos _, fun _ => ⟨j, by simp [basisAt], ?_⟩⟩
      intro k hk
      simp [basisAt, hk.ne']
    | succ i => simpa [basisAt] using ascLexLT_single_one_iff i j

/-- **The collection consisting of zero and the basis digits.** This is a Zeckendorf collection,
and the immediate predecessor of the basis digit at index `m + 1` is the basis digit at `m`. -/
public theorem isZeckendorfCollection_zero_insert_range_single_one :
    IsZeckendorfCollection (insert 0 (Set.range fun i : ℕ => single i 1)) ∧
      ∀ m : ℕ, IsImmediatePredecessor (insert 0 (Set.range fun i : ℕ => single i 1))
        (single (m + 1) 1) (single m 1) := by
  have hrange : Set.range basisAt = insert 0 (Set.range fun i : ℕ => single i 1) := by
    ext z
    constructor
    · rintro ⟨n, rfl⟩
      cases n with
      | zero => exact Set.mem_insert _ _
      | succ i => exact Set.mem_insert_of_mem _ (Set.mem_range_self i)
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨i + 1, rfl⟩
  rw [← hrange]
  have hpred (n : ℕ) :
      IsImmediatePredecessor (Set.range basisAt) (basisAt (n + 1)) (basisAt n) := by
    refine ⟨Set.mem_range_self n, (ascLexLT_basisAt_iff _ _).mpr n.lt_succ_self, ?_⟩
    rintro _ ⟨i, rfl⟩ hi
    rcases (Nat.lt_succ_iff.mp ((ascLexLT_basisAt_iff _ _).mp hi)).eq_or_lt with rfl | h
    · exact Or.inl rfl
    · exact Or.inr ((ascLexLT_basisAt_iff _ _).mpr h)
  refine ⟨⟨⟨0, rfl⟩, fun i => ⟨i + 1, rfl⟩, ?_, ?_⟩, fun m => hpred (m + 1)⟩
  · rintro _ ⟨n, rfl⟩
    have hcut : {z | z ∈ Set.range basisAt ∧ AscLexLT z (basisAt n)} = basisAt '' Set.Iio n := by
      ext z
      constructor
      · rintro ⟨⟨i, rfl⟩, hi⟩
        exact ⟨i, (ascLexLT_basisAt_iff _ _).mp hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨Set.mem_range_self i, (ascLexLT_basisAt_iff _ _).mpr hi⟩
    rw [hcut]
    exact (Set.finite_Iio n).image _
  · rintro _ ⟨i, rfl⟩ _ ⟨⟨j, rfl⟩, hij, hmin⟩ hne
    have hij' := (ascLexLT_basisAt_iff _ _).mp hij
    have heq : j = i + 1 := by
      rcases hmin _ (Set.mem_range_self (i + 1)) ((ascLexLT_basisAt_iff _ _).mpr i.lt_succ_self)
          with heq | hlt
      · by_contra hne'
        have hgt : i + 1 < j := by omega
        have h := (ascLexLT_basisAt_iff _ _).mpr hgt
        rw [heq] at h
        exact (Nat.lt_irrefl j) ((ascLexLT_basisAt_iff j j).mp h)
      · have := (ascLexLT_basisAt_iff _ _).mp hlt
        omega
    subst j
    cases i with
    | zero => exact (hne (by simp [basisAt])).elim
    | succ i =>
      refine ⟨i + 1, i.succ_pos, ?_, ?_⟩
      · simpa [basisAt, filter_single_of_pos (· < i + 1) i.lt_succ_self] using hpred (i + 1)
      · simp [basisAt]

end

end MetaMathlibExt
