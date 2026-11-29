/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.Justesen
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FinCases

/-! # Binary Justesen code tests

Use the power basis $(1,t)$ of $\mathbb F_2[t]/(t^2+t+1)$. The blocks below are tabulated
by hand using $t^2=t+1$, $t(t+1)=1$, and $(t+1)^2=t$.
-/

namespace Cslib.CodingTheory.JustesenTests

open Justesen Polynomial

noncomputable section

private def f : (ZMod 2)[X] := X ^ 2 + X + 1

private theorem f_monic : f.Monic := by
  have hX : (X : (ZMod 2)[X]).degree < (X ^ 2 : (ZMod 2)[X]).degree := by simp
  unfold f
  refine ((monic_X_pow 2).add_of_left hX).add_of_left ?_
  rw [degree_add_eq_left_of_degree_lt hX]
  simp

private theorem f_degree : f.natDegree = 2 := by
  have hX : (X : (ZMod 2)[X]).natDegree < (X ^ 2 : (ZMod 2)[X]).natDegree := by simp
  unfold f
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_add_eq_left_of_natDegree_lt hX]
  · simp
  · rw [natDegree_add_eq_left_of_natDegree_lt hX]
    simp

private instance : Fact (Irreducible f) := ⟨by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [f_degree]
  · have h : ∀ x : ZMod 2, x ^ 2 + x + 1 ≠ 0 := by decide
    simpa [IsRoot, f] using h⟩

private abbrev F₄ := AdjoinRoot f
private def t : F₄ := AdjoinRoot.root f
private def basis : Module.Basis (Fin 2) (ZMod 2) F₄ :=
  (AdjoinRoot.powerBasis' f_monic).basis.reindex (finCongr f_degree)

private def coords : F₄ ≃+ (Fin 2 → ZMod 2) := basis.equivFun.toAddEquiv

private instance : Finite F₄ := Finite.of_injective _ coords.injective

private theorem coord_card : Nat.card F₄ = 4 := by
  rw [Nat.card_congr coords.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  rfl

private theorem dimZero : 0 ≤ Nat.card F₄ - 1 := Nat.zero_le _
private theorem dimOne : 1 ≤ Nat.card F₄ - 1 := by
  rw [coord_card]
  decide
private theorem dimTwo : 2 ≤ Nat.card F₄ - 1 := by
  rw [coord_card]
  decide
private theorem dimThree : 3 ≤ Nat.card F₄ - 1 := by rw [coord_card]

private theorem basis_apply (i : Fin 2) : basis i = t ^ i.val := by
  rw [basis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
  rfl

private theorem coords_one : coords 1 = ![1, 0] := by
  rw [← show basis 0 = 1 by simp [basis_apply]]
  funext i
  fin_cases i <;> simp [coords]

private theorem coords_t : coords t = ![0, 1] := by
  rw [← show basis 1 = t by simp [basis_apply]]
  funext i
  fin_cases i <;> simp [coords]

private theorem coords_t_add_one : coords (t + 1) = ![1, 1] := by
  rw [map_add, coords_t, coords_one]
  decide

private theorem field_cases (a : F₄) : a = 0 ∨ a = 1 ∨ a = t ∨ a = t + 1 := by
  have allBits : ∀ v : Fin 2 → ZMod 2,
      v = 0 ∨ v = ![1, 0] ∨ v = ![0, 1] ∨ v = ![1, 1] := by decide
  simpa only [← coords_t_add_one, ← coords_t, ← coords_one, ← map_zero coords,
    EmbeddingLike.apply_eq_iff_eq] using allBits (coords a)

private theorem unit_cases (u : F₄ˣ) : (u : F₄) = 1 ∨ ↑u = t ∨ ↑u = t + 1 :=
  (field_cases u).resolve_left u.ne_zero

private theorem add_self_zero (a : F₄) : a + a = 0 := by
  apply coords.injective
  rw [map_add, map_zero]
  have h : ∀ x : ZMod 2, x + x = 0 := by decide
  exact funext fun i ↦ h (coords a i)

private theorem t_mul_t : t * t = t + 1 := by
  have h : t * t + (t + 1) = 0 := by
    have hroot := AdjoinRoot.eval₂_root f
    change (X ^ 2 + X + 1 : (ZMod 2)[X]).eval₂ (AdjoinRoot.of f) t = 0 at hroot
    rwa [eval₂_add, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one, pow_two, add_assoc] at hroot
  exact add_right_cancel (h.trans (add_self_zero (t + 1)).symm)

private theorem t_mul_t_add_one : t * (t + 1) = 1 := by
  rw [mul_add, t_mul_t, mul_one, add_comm t 1, add_assoc, add_self_zero, add_zero]

private theorem t_add_one_mul_self : (t + 1) * (t + 1) = t := by
  rw [add_mul, t_mul_t_add_one, one_mul, add_comm t 1, ← add_assoc, add_self_zero, zero_add]

private theorem t_ne_zero : t ≠ 0 := by
  intro h
  simpa [coords_t] using congrFun (congrArg coords h) (1 : Fin 2)

private theorem t_ne_one : t ≠ 1 := by
  intro h
  simpa [coords_t, coords_one] using congrFun (congrArg coords h) (0 : Fin 2)

private def ofBlocks (atOne atT atTOne : Fin 4 → ZMod 2) : F₄ˣ × Fin 4 → ZMod 2 := by
  classical
  exact fun (u, j) ↦ if (u : F₄) = 1 then atOne j else if (u : F₄) = t then atT j else atTOne j

private def wordOne : F₄ˣ × Fin 4 → ZMod 2 :=
  ofBlocks ![1, 0, 1, 0] ![1, 0, 0, 1] ![1, 0, 1, 1]

private def wordT : F₄ˣ × Fin 4 → ZMod 2 :=
  ofBlocks ![0, 1, 0, 1] ![0, 1, 1, 1] ![0, 1, 1, 0]

private def wordTOne : F₄ˣ × Fin 4 → ZMod 2 :=
  ofBlocks ![1, 1, 1, 1] ![1, 1, 1, 0] ![1, 1, 0, 1]

private theorem evalOne (u : F₄ˣ) (j : Fin 4) :
    wordOne (u, j) = wozencraftEncode coords u 1 j := by
  refine Fin.addCases (m := 2) (n := 2) (fun i ↦ ?_) (fun i ↦ ?_) j
  · rw [wozencraftEncode_left]
    rcases unit_cases u with h | h | h <;> fin_cases i <;>
      simp [wordOne, ofBlocks, h, coords_one, t_ne_one]
  · rw [Fin.natAdd_eq_addNat, wozencraftEncode_right]
    rcases unit_cases u with h | h | h <;> fin_cases i <;>
      simp [wordOne, ofBlocks, h, coords_one, coords_t, coords_t_add_one, t_ne_one, t_ne_zero]

private theorem evalT (u : F₄ˣ) (j : Fin 4) :
    wordT (u, j) = wozencraftEncode coords u t j := by
  refine Fin.addCases (m := 2) (n := 2) (fun i ↦ ?_) (fun i ↦ ?_) j
  · rw [wozencraftEncode_left]
    rcases unit_cases u with h | h | h <;> fin_cases i <;>
      simp [wordT, ofBlocks, h, coords_t, t_ne_one]
  · rw [Fin.natAdd_eq_addNat, wozencraftEncode_right]
    rcases unit_cases u with h | h | h <;> fin_cases i <;>
      simp [wordT, ofBlocks, h, coords_one, coords_t, coords_t_add_one, t_ne_one, t_ne_zero,
        t_mul_t, mul_comm (t + 1) t, t_mul_t_add_one]

private theorem evalTOne (u : F₄ˣ) (j : Fin 4) :
    wordTOne (u, j) = wozencraftEncode coords u (t + 1) j := by
  refine Fin.addCases (m := 2) (n := 2) (fun i ↦ ?_) (fun i ↦ ?_) j
  · rw [wozencraftEncode_left]
    rcases unit_cases u with h | h | h <;> fin_cases i <;>
      simp [wordTOne, ofBlocks, h, coords_t_add_one, t_ne_one]
  · rw [Fin.natAdd_eq_addNat, wozencraftEncode_right]
    rcases unit_cases u with h | h | h <;> fin_cases i <;>
      simp [wordTOne, ofBlocks, h, coords_one, coords_t, coords_t_add_one, t_ne_one, t_ne_zero,
        t_mul_t_add_one, t_add_one_mul_self]

private theorem constant_mem (a : F₄) (w : F₄ˣ × Fin 4 → ZMod 2)
    (h : ∀ u j, w (u, j) = wozencraftEncode coords u a j) : w ∈ code coords 1 dimOne :=
  (mem_code_iff coords dimOne).2
    ⟨C a, degree_C_le.trans_lt (by simp), by simpa only [eval_C] using h⟩

-- Exactly the four hand-tabulated words occur for outer dimension one.
example (w : F₄ˣ × Fin 4 → ZMod 2) :
    w ∈ code coords 1 dimOne ↔ w = 0 ∨ w = wordOne ∨ w = wordT ∨ w = wordTOne := by
  constructor
  · intro hw
    obtain ⟨p, hp, hpw⟩ := (mem_code_iff coords dimOne).1 hw
    have hconst : p = C (p.coeff 0) := by
      by_cases hp0 : p = 0
      · simp [hp0]
      exact eq_C_of_natDegree_le_zero (Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hp0).mpr hp))
    rw [hconst] at hpw
    simp only [eval_C] at hpw
    rcases field_cases (p.coeff 0) with h | h | h | h <;> simp only [h] at hpw
    · exact Or.inl (funext fun (u, j) ↦ by simpa using hpw u j)
    · exact Or.inr (Or.inl (funext fun (u, j) ↦ (hpw u j).trans (evalOne u j).symm))
    · exact Or.inr (Or.inr (Or.inl (funext fun (u, j) ↦ (hpw u j).trans (evalT u j).symm)))
    · exact Or.inr (Or.inr (Or.inr (funext fun (u, j) ↦ (hpw u j).trans (evalTOne u j).symm)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact (code coords 1 dimOne).zero_mem
    · exact constant_mem 1 _ evalOne
    · exact constant_mem t _ evalT
    · exact constant_mem (t + 1) _ evalTOne

-- At dimension zero the zero word is the only word.
example (w : F₄ˣ × Fin 4 → ZMod 2) : w ∈ code coords 0 dimZero ↔ w = 0 := by
  constructor
  · intro hw
    obtain ⟨p, hp, hpw⟩ := (mem_code_iff coords dimZero).1 hw
    have hp0 : p = 0 := by
      by_contra hn
      have hdeg := (natDegree_lt_iff_degree_lt hn).mpr hp
      omega
    exact funext fun (u, j) ↦ by simpa [hp0] using hpw u j
  · rintro rfl
    exact (code coords 0 dimZero).zero_mem

-- A nonconstant outer polynomial uses different input symbols at different positions.
private def wordX : F₄ˣ × Fin 4 → ZMod 2 :=
  ofBlocks ![1, 0, 1, 0] ![0, 1, 1, 1] ![1, 1, 0, 1]

example : wordX ∈ code coords 2 dimTwo := by
  refine (mem_code_iff coords dimTwo).2 ⟨X, by simp, fun u j ↦ ?_⟩
  rw [eval_X]
  rcases unit_cases u with h | h | h
  · rw [h, ← evalOne]
    simp [wordX, wordOne, ofBlocks, h]
  · rw [h, ← evalT]
    simp [wordX, wordT, ofBlocks, h, t_ne_one]
  · rw [h, ← evalTOne]
    simp [wordX, wordTOne, ofBlocks, h, t_ne_zero]

-- The first block of 1 agrees at positions 1 and t; the second block differs.
example : wozencraftEncode coords (1 : F₄ˣ) 1 (Fin.castAdd 2 0) = 1 ∧
    wozencraftEncode coords (Units.mk0 t t_ne_zero) 1 (Fin.castAdd 2 0) = 1 ∧
    wozencraftEncode coords (1 : F₄ˣ) 1 (Fin.natAdd 2 0) = 1 ∧
    wozencraftEncode coords (Units.mk0 t t_ne_zero) 1 (Fin.natAdd 2 0) = 0 := by
  simp only [wozencraftEncode_left, Fin.natAdd_eq_addNat, wozencraftEncode_right,
    Units.val_one, Units.val_mk0, mul_one, coords_one, coords_t]
  decide

-- Zero gives the same all-zero block at any two positions.
example (u v : F₄ˣ) : wozencraftEncode coords u 0 = wozencraftEncode coords v 0 := by
  simp

-- Three nonzero positions with four bits each give twelve binary positions.
example : Nat.card (F₄ˣ × Fin 4) = 12 := by
  rw [Nat.card_prod, Nat.card_units, coord_card, Nat.card_fin]

-- The upper-endpoint dimension gives 64 words.
example : Nat.card (code coords 3 dimThree) = 64 := card_code_binary coords dimThree

-- Four is too large, and an unbounded cutoff cannot be used as a Justesen code.
example : ¬ 4 ≤ Nat.card F₄ - 1 := by
  rw [coord_card]
  decide

#check_failure (0 : F₄ˣ × Fin 4 → ZMod 2) ∈ code coords 4

end

end Cslib.CodingTheory.JustesenTests
