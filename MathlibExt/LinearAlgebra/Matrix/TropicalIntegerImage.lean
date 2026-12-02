/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.Tropical.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Integer images of max-plus matrices with zero last row

For a real matrix with zero last row and noninteger entries in every other row, the existence
of a real vector with integer max-plus image reduces to a system with the last row and one
column deleted.

The three-row case of this result is promoted from this repository's FormalizedPapers
formalization of Peter Butkovič's
*On integer images of max-plus linear mappings* (2018), Section 3, Problem P6, system (10)
and Remark 3.14. The source module is
`FormalizedPapers.Combinatorics.Butkovic2018.MaxPlusIntegerImages.ThreeRows`.
-/

open MaxTropical
open scoped Matrix

namespace Matrix

private theorem untrop_dotProduct_eq_sup {ι : Type*} [Fintype ι] (a x : ι → ℝ) :
    untrop ((fun j ↦ trop (a j : WithBot ℝ)) ⬝ᵥ (fun j ↦ trop (x j : WithBot ℝ))) =
      Finset.univ.sup (fun j ↦ ((a j + x j : ℝ) : WithBot ℝ)) := by
  rw [dotProduct, MaxTropical.Finset.untrop_sum']
  congr 1

private theorem untrop_dotProduct_eq_sup' {ι : Type*} [Fintype ι] [Nonempty ι] (a x : ι → ℝ) :
    untrop ((fun j ↦ trop (a j : WithBot ℝ)) ⬝ᵥ (fun j ↦ trop (x j : WithBot ℝ))) =
      ↑(Finset.univ.sup' Finset.univ_nonempty (fun j ↦ a j + x j)) := by
  rw [untrop_dotProduct_eq_sup, Finset.coe_sup']
  congr 1

/-- A real matrix with zero last row and noninteger entries in the other rows has an integer
max-plus image iff one can delete a column `k` and find a nonpositive real vector on the remaining
columns whose max-plus image in each non-last row is an integer at least as large as the
corresponding entry of column `k`. The last row is omitted from the reduced system. Products
are rowwise dot products in `MaxTropical (WithBot ℝ)`.

With no columns, neither side holds. With one column and at least one non-last row, deletion
leaves an empty dot product in that row, which is tropical zero and cannot equal any embedded
integer. The column typicality assumption of the three-row case implies nonintegrality in the
non-last rows when the last row is zero. -/
public theorem exists_int_maxTropical_dotProduct_iff_of_lastRow_eq_zero {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin n) ℝ) (hlast : ∀ j, A (Fin.last m) j = 0)
    (hfract : ∀ (i : Fin m) (j : Fin n), Int.fract (A (Fin.castSucc i) j) ≠ 0) :
    (∃ x : Fin n → ℝ, ∀ i, ∃ q : ℤ,
      (fun j ↦ trop (A i j : WithBot ℝ)) ⬝ᵥ (fun j ↦ trop (x j : WithBot ℝ)) =
        trop ((q : ℝ) : WithBot ℝ)) ↔
    ∃ (k : Fin n) (z : {j : Fin n // j ≠ k} → ℝ), (∀ j, z j ≤ 0) ∧
      ∀ i : Fin m, ∃ q : ℤ,
        (fun j : {j : Fin n // j ≠ k} ↦ trop (A (Fin.castSucc i) j : WithBot ℝ)) ⬝ᵥ
          (fun j ↦ trop (z j : WithBot ℝ)) = trop ((q : ℝ) : WithBot ℝ) ∧
        A (Fin.castSucc i) k ≤ (q : ℝ) := by
  rcases n with _ | n
  · constructor
    · rintro ⟨x, hx⟩
      obtain ⟨q, hq⟩ := hx (Fin.last m)
      have hbot : (⊥ : WithBot ℝ) = ((q : ℝ) : WithBot ℝ) := by
        simpa [dotProduct] using congrArg untrop hq
      exact (WithBot.bot_ne_coe hbot).elim
    · rintro ⟨k, -⟩
      exact k.elim0
  simp only [← untrop_inj_iff, untrop_dotProduct_eq_sup', untrop_dotProduct_eq_sup, untrop_trop,
    WithBot.coe_eq_coe]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨qLast, hqLast⟩ := hx (Fin.last m)
    have hmax : Finset.univ.sup' Finset.univ_nonempty x = (qLast : ℝ) := by
      simpa only [hlast, zero_add] using hqLast
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    have hxk : x k = (qLast : ℝ) := hk.symm.trans hmax
    refine ⟨k, fun j ↦ x j - (qLast : ℝ), fun j ↦ sub_nonpos.mpr ?_, ?_⟩
    · rw [← hmax]
      exact Finset.le_sup' x (Finset.mem_univ j.1)
    · intro i
      obtain ⟨q, hq⟩ := hx (Fin.castSucc i)
      have hle (j : Fin (n + 1)) : A (Fin.castSucc i) j + x j ≤ (q : ℝ) :=
        hq ▸ Finset.le_sup' (fun j ↦ A (Fin.castSucc i) j + x j) (Finset.mem_univ j)
      obtain ⟨l, _, hl⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j ↦ A (Fin.castSucc i) j + x j)
      have hxl : A (Fin.castSucc i) l + x l = (q : ℝ) := hl.symm.trans hq
      have hlk : l ≠ k := by
        rintro rfl
        have hA : A (Fin.castSucc i) l = ((q - qLast : ℤ) : ℝ) := by
          rw [Int.cast_sub]
          linarith
        exact hfract i l (by rw [hA, Int.fract_intCast])
      refine ⟨q - qLast, le_antisymm ?_ ?_, ?_⟩
      · apply Finset.sup_le
        intro j _
        rw [WithBot.coe_le_coe, Int.cast_sub]
        have := hle j
        linarith
      · let j : {j : Fin (n + 1) // j ≠ k} := ⟨l, hlk⟩
        have hterm : ((q - qLast : ℤ) : ℝ) = A (Fin.castSucc i) j + (x j - (qLast : ℝ)) := by
          change _ = A (Fin.castSucc i) l + (x l - (qLast : ℝ))
          rw [Int.cast_sub]
          linarith
        rw [hterm]
        exact Finset.le_sup
          (f := fun j : {j : Fin (n + 1) // j ≠ k} ↦
            ((A (Fin.castSucc i) j + (x j - (qLast : ℝ)) : ℝ) : WithBot ℝ)) (Finset.mem_univ j)
      · rw [Int.cast_sub]
        have := hle k
        linarith
  · rintro ⟨k, z, hz, hrows⟩
    let x (j : Fin (n + 1)) : ℝ := if hj : j = k then 0 else z ⟨j, hj⟩
    refine ⟨x, fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · refine ⟨0, ?_⟩
      have hxk : x k = 0 := by simp [x]
      simp only [Int.cast_zero]
      change Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A (Fin.last m) j + x j) = (0 : ℝ)
      simp only [hlast, zero_add]
      apply le_antisymm
      · apply Finset.sup'_le
        intro j _
        by_cases hj : j = k
        · rw [hj, hxk]
        · simpa [x, hj] using hz ⟨j, hj⟩
      · exact hxk ▸ Finset.le_sup' x (Finset.mem_univ k)
    · obtain ⟨q, hq, hk⟩ := hrows i
      refine ⟨q, le_antisymm ?_ ?_⟩
      · apply Finset.sup'_le
        intro j _
        by_cases hj : j = k
        · simpa [x, hj] using hk
        · have hterm := Finset.le_sup
            (f := fun j : {j : Fin (n + 1) // j ≠ k} ↦ ((A (Fin.castSucc i) j + z j : ℝ) : WithBot ℝ))
            (Finset.mem_univ ⟨j, hj⟩)
          rw [hq, WithBot.coe_le_coe] at hterm
          simpa [x, hj] using hterm
      · rw [← WithBot.coe_le_coe, ← hq]
        apply Finset.sup_le
        intro j _
        rw [WithBot.coe_le_coe]
        simpa only [x, dite_eq_right j.property] using
          (Finset.le_sup' (fun j ↦ A (Fin.castSucc i) j + x j) (Finset.mem_univ j.1))

end Matrix
