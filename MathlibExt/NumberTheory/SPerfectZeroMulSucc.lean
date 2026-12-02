/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SPerfect
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Infinitely many weighted perfect numbers with weights zero and a fixed natural number

The old proper divisors keep their weights, the original number receives weight `m`, and all
other proper divisors of the larger number receive weight zero. Starting from the product
`(m + 1) * (m² + m + 1)`, iterating this lift gives infinitely many positive examples.

## References

* Tyler Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*,
  Journal of Integer Sequences 27 (2024), Article 24.7.5, Lemma 5 and Theorem 6.
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Ross/ross3.pdf
-/

namespace MetaMathlibExt

/-- If `n` is `{0, m}`-perfect with `m ≥ 1`, then so is `(m + 1) * n`.

Source: Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*, JIS 27 (2024),
Article 24.7.5, Lemma 5 (`jis-2024-24.7.5-lem-5`). No sign hypothesis is
needed: a `{0, m}`-perfect number satisfies `n - 1 ≥ 0`. -/
public theorem isSPerfect_zero_mul_succ (m : ℕ) (hm : 1 ≤ m) (n : ℤ)
    (h : IsSPerfect {0, (m : ℤ)} n) : IsSPerfect {0, (m : ℤ)} ((m + 1) * n) := by
  obtain ⟨hn, lam, hmem, hsum⟩ := h
  let N := n.natAbs
  let M := (m + 1) * N
  let D := N.properDivisors.erase 1
  let E := M.properDivisors.erase 1
  have hN : 1 < N := hn
  have hsum' : n = 1 + ∑ d ∈ D, lam d * (d : ℤ) := hsum
  have hn0 : 0 ≤ n := by
    have hnSum : 0 ≤ ∑ d ∈ D, lam d * (d : ℤ) := by
      refine Finset.sum_nonneg fun d hd => ?_
      have hweight := hmem d hd
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hweight
      rcases hweight with hzero | hm'
      · rw [hzero, zero_mul]
      · rw [hm']
        exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    linarith
  have hcast : (N : ℤ) = n := Int.natAbs_of_nonneg hn0
  have hNM : N < M := by
    calc
      N = 1 * N := (one_mul _).symm
      _ < M := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have habs : (((m : ℤ) + 1) * n).natAbs = M := by
    rw [Int.natAbs_mul, ← Nat.cast_succ, Int.natAbs_natCast]
  have hdvd : N ∣ M := ⟨m + 1, Nat.mul_comm _ _⟩
  have hNE : N ∈ E :=
    Finset.mem_erase.mpr ⟨(ne_of_gt hN), Nat.mem_properDivisors.mpr ⟨hdvd, hNM⟩⟩
  have hproper (d : ℕ) (hd : d ∈ D) : d ∣ N ∧ d < N :=
    Nat.mem_properDivisors.mp (Finset.mem_erase.mp hd).2
  have hND : N ∉ D := fun hd => (lt_irrefl N) (hproper N hd).2
  have hins : insert N D ⊆ E := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact hNE
    · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hd).1,
        Nat.mem_properDivisors.mpr ⟨(hproper d hd).1.trans hdvd, (hproper d hd).2.trans hNM⟩⟩
  let weight (d : ℕ) : ℤ := if d = N then m else if d ∈ D then lam d else 0
  have hweight_old (d : ℕ) (hd : d ∈ D) : weight d = lam d := by
    simp only [weight, ite_eq_right (hproper d hd).2.ne, ite_eq_left hd]
  have hlarge : 1 < M := hN.trans hNM
  rw [IsSPerfect, habs]
  refine ⟨hlarge, weight, ?_, ?_⟩
  · intro d _
    by_cases hnew : d = N
    · simp [weight, hnew]
    by_cases hold : d ∈ D
    · rw [hweight_old d hold]
      exact hmem d hold
    · simp [weight, hnew, hold]
  · change ((m : ℤ) + 1) * n = 1 + ∑ d ∈ E, weight d * (d : ℤ)
    have hcomp : (∑ d ∈ E, weight d * (d : ℤ)) =
        (m : ℤ) * n + ∑ d ∈ D, lam d * (d : ℤ) := by
      have hzero (d : ℕ) (_ : d ∈ E) (hd : d ∉ insert N D) : weight d * (d : ℤ) = 0 := by
        have hdn : d ≠ N := fun hdn => hd (Finset.mem_insert.mpr (Or.inl hdn))
        have hdD : d ∉ D := fun hdD => hd (Finset.mem_insert.mpr (Or.inr hdD))
        simp [weight, hdn, hdD]
      rw [← Finset.sum_subset hins hzero, Finset.sum_insert hND]
      simp only [show weight N = (m : ℤ) by simp [weight], hcast]
      congr 1
      exact Finset.sum_congr rfl fun d hd => by rw [hweight_old d hd]
    rw [hcomp]
    linarith

-- Weight the two distinct factors A and B by m and every other proper divisor by zero.
private theorem isSPerfect_zero_seed (m : ℕ) (hm : 1 ≤ m) :
    IsSPerfect {0, (m : ℤ)} ((m + 1) * (m ^ 2 + m + 1) : ℕ) := by
  let A := m + 1
  let B := m ^ 2 + m + 1
  have hA : 1 < A := by dsimp [A]; omega
  have hAB : A < B := by dsimp [A, B]; nlinarith [show 0 < m ^ 2 by positivity]
  have hB := hA.trans hAB
  let D := (A * B).properDivisors.erase 1
  have ha : A ∈ D := Finset.mem_erase.mpr ⟨hA.ne', Nat.mem_properDivisors.mpr
    ⟨dvd_mul_right A B, by simpa using Nat.mul_lt_mul_of_pos_left hB (by omega : 0 < A)⟩⟩
  have hb : B ∈ D := Finset.mem_erase.mpr ⟨hB.ne', Nat.mem_properDivisors.mpr
    ⟨dvd_mul_left B A, by simpa using Nat.mul_lt_mul_of_pos_right hA (by omega : 0 < B)⟩⟩
  have hsub : {A, B} ⊆ D := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  let w (d : ℕ) : ℤ := if d ∈ ({A, B} : Finset ℕ) then m else 0
  change IsSPerfect {0, (m : ℤ)} ((A * B : ℕ) : ℤ)
  rw [IsSPerfect, Int.natAbs_natCast]
  refine ⟨by nlinarith, w, fun d _ => ?_, ?_⟩
  · dsimp only [w]
    split <;> simp
  · change _ = 1 + ∑ d ∈ D, w d * (d : ℤ)
    rw [← Finset.sum_subset hsub (fun d _ hd => by simp only [w, ite_eq_right hd, zero_mul]),
      Finset.sum_pair hAB.ne]
    simp [w, A, B]
    ring

/-- There are infinitely many (positive) `{0, m}`-perfect numbers for every
`m ≥ 1`.

Source: Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*, JIS 27 (2024),
Article 24.7.5, Theorem 6 (`jis-2024-24.7.5-thm-6`). -/
public theorem setOf_isSPerfect_zero_infinite (m : ℕ) (hm : 1 ≤ m) :
    {n : ℕ | IsSPerfect {0, (m : ℤ)} n}.Infinite := by
  let seed := (m + 1) * (m ^ 2 + m + 1)
  let f (j : ℕ) := (m + 1) ^ j * seed
  have hstep (j : ℕ) : f (j + 1) = (m + 1) * f j := by
    simp only [f, pow_succ']; ac_rfl
  have hmem (j : ℕ) : IsSPerfect {0, (m : ℤ)} (f j) := by
    induction j with
    | zero => simpa [f, seed] using isSPerfect_zero_seed m hm
    | succ j ih =>
      rw [hstep, Nat.cast_mul, Nat.cast_add_one]
      exact isSPerfect_zero_mul_succ m hm _ ih
  have hmono : StrictMono f := strictMono_nat_of_lt_succ fun j => by
    have hpos : 0 < f j := by dsimp [f, seed]; positivity
    rw [hstep]
    simpa using Nat.mul_lt_mul_of_pos_right (by omega : 1 < m + 1) hpos
  have hsub : Set.range f ⊆ {n : ℕ | IsSPerfect {0, (m : ℤ)} n} := by
    rintro _ ⟨j, rfl⟩
    exact hmem j
  exact Set.Infinite.mono hsub (Set.infinite_range_of_injective hmono.injective)

end MetaMathlibExt
