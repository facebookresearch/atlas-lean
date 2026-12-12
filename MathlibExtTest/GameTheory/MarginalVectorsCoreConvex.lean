/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MarginalVectorsCoreConvex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

@[expose] public section

/-! # Tests for convexity from core marginal vectors

On a two-player set, a strictly convex game whose marginal vectors are both core
allocations: the convexity corollary, its use on the non-degenerate instance, and a
strictness check showing the instance is not vacuous.
-/

open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.BondarevaShapleyWanted
open MathlibExt.GameTheory.MarginalVectorsCoreConvexWanted

namespace MathlibExtTest.GameTheory.MarginalVectorsCoreConvex

open scoped Classical in
/-- Worths of the two-player test game. -/
private noncomputable def testWorth (S : Set (Fin 2)) : ℝ :=
  if (0 : Fin 2) ∈ S ∧ (1 : Fin 2) ∈ S then 3
  else if (0 : Fin 2) ∈ S ∨ (1 : Fin 2) ∈ S then 1 else 0

/-- A two-player strictly convex game: singletons are worth `1`, the pair `3`. -/
private noncomputable def testGame : CoopGame (Fin 2) where
  charFun := testWorth
  empty := by
    show testWorth ∅ = 0
    simp [testWorth]

/-- Unfolding the test game's worths. -/
private theorem testGame_charFun (S : Set (Fin 2)) :
    testGame.charFun S = testWorth S := rfl

/-- The first singleton is worth `1`. -/
private theorem testGame_single_zero : testGame.charFun {(0 : Fin 2)} = 1 := by
  simp [testGame_charFun, testWorth]

/-- The second singleton is worth `1`. -/
private theorem testGame_single_one : testGame.charFun {(1 : Fin 2)} = 1 := by
  simp [testGame_charFun, testWorth]

/-- Both players together are worth `3` when the second arrives last. -/
private theorem testGame_insert_one_zero :
    testGame.charFun (insert (1 : Fin 2) ({(0 : Fin 2)} : Set (Fin 2))) = 3 := by
  simp [testGame_charFun, testWorth]

/-- Both players together are worth `3` when the first arrives last. -/
private theorem testGame_insert_zero_one :
    testGame.charFun (insert (0 : Fin 2) ({(1 : Fin 2)} : Set (Fin 2))) = 3 := by
  simp [testGame_charFun, testWorth]

/-- The grand coalition is worth `3`. -/
private theorem testGame_univ : testGame.charFun Set.univ = 3 := by
  simp [testGame_charFun, testWorth]

/-- A lone arrival is worth `1` for the first player. -/
private theorem testGame_insert_zero_empty :
    testGame.charFun (insert (0 : Fin 2) (∅ : Set (Fin 2))) = 1 := by
  have hins : insert (0 : Fin 2) (∅ : Set (Fin 2)) = {(0 : Fin 2)} := by simp
  rw [hins, testGame_single_zero]

/-- A lone arrival is worth `1` for the second player. -/
private theorem testGame_insert_one_empty :
    testGame.charFun (insert (1 : Fin 2) (∅ : Set (Fin 2))) = 1 := by
  have hins : insert (1 : Fin 2) (∅ : Set (Fin 2)) = {(1 : Fin 2)} := by simp
  rw [hins, testGame_single_one]

/-- Every element of `Fin 2` is `0` or `1`. -/
private theorem fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  have h : x.val = 0 ∨ x.val = 1 := by
    have hlt := x.isLt
    omega
  cases h with
  | inl h0 => exact Or.inl (Fin.ext_iff.mpr (by simpa using h0))
  | inr h1 => exact Or.inr (Fin.ext_iff.mpr (by simpa using h1))

/-- Every finset of `Fin 2` is one of four. -/
private theorem finset_two_cases (S : Finset (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
  have hcard : S.card ≤ 2 := by
    have h := Finset.card_le_univ S
    rwa [Fintype.card_fin] at h
  have h02 : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  cases h02 with
  | inl h0 =>
    exact Or.inl (Finset.card_eq_zero.mp h0)
  | inr h12 =>
    cases h12 with
    | inl h1 =>
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      cases fin_two_cases a with
      | inl ha0 =>
        subst ha0
        exact Or.inr (Or.inl rfl)
      | inr ha1 =>
        subst ha1
        exact Or.inr (Or.inr (Or.inl rfl))
    | inr h2 =>
      have huniv : S = Finset.univ := Finset.eq_univ_of_card S (by rw [h2, Fintype.card_fin])
      have huniv2 : Finset.univ = ({0, 1} : Finset (Fin 2)) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton]
        cases fin_two_cases i with
        | inl hi0 =>
          subst hi0
          simp
        | inr hi1 =>
          subst hi1
          simp
      exact Or.inr (Or.inr (Or.inr (by rw [huniv, huniv2])))

/-- The two players are distinct. -/
private theorem fin_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

/-- Payoffs adding to `3` with each at least `1` form a core allocation. -/
private theorem core_of_marg_values {m : Fin 2 → ℝ} {m0 m1 : ℝ}
    (hm0 : m 0 = m0) (hm1 : m 1 = m1)
    (heff : m0 + m1 = 3) (hle0 : 1 ≤ m0) (hle1 : 1 ≤ m1) :
    IsCoreAllocation testGame m := by
  refine ⟨?_, ?_⟩
  · simp only [Fin.sum_univ_two, hm0, hm1, heff, testGame_univ]
  · intro S
    cases finset_two_cases S with
    | inl h =>
      subst h
      simp only [Finset.coe_empty, testGame.empty, Finset.sum_empty]
      exact le_refl 0
    | inr h =>
      cases h with
      | inl h =>
        subst h
        simp only [Finset.coe_singleton, testGame_single_zero, Finset.sum_singleton, hm0]
        exact hle0
      | inr h =>
        cases h with
        | inl h =>
          subst h
          simp only [Finset.coe_singleton, testGame_single_one, Finset.sum_singleton, hm1]
          exact hle1
        | inr h =>
          subst h
          have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
          simp only [Finset.coe_insert, Finset.coe_singleton, testGame_insert_zero_one,
            Finset.sum_insert h01, Finset.sum_singleton, hm0, hm1, heff]
          exact le_refl 3

/-- Both marginal vectors of the test game are core allocations. -/
private theorem testGame_mem_core :
    ∀ σ : Fin (Fintype.card (Fin 2)) ≃ Fin 2,
      IsCoreAllocation testGame (fun i =>
        testGame.charFun (insert i {j | σ.symm j < σ.symm i}) -
          testGame.charFun {j | σ.symm j < σ.symm i}) := by
  intro σ
  have hcard2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  have h02 : (σ.symm 0).val = 0 ∨ (σ.symm 0).val = 1 := by
    have hlt := (σ.symm 0).isLt
    omega
  cases h02 with
  | inl hz =>
    have hs0 : σ.symm 0 = 0 := Fin.ext_iff.mpr (by simpa using hz)
    have h1ne : σ.symm 1 ≠ σ.symm 0 := fun h =>
      fin_one_ne_zero (Equiv.injective σ.symm h)
    have hs1 : σ.symm 1 = 1 := by
      cases fin_two_cases (σ.symm 1) with
      | inl h => exact False.elim (h1ne (h.trans hs0.symm))
      | inr h => exact h
    have hP0 : {j : Fin 2 | σ.symm j < σ.symm 0} = ∅ := by
      rw [hs0]
      ext j
      simp
    have hm0 : testGame.charFun (insert 0 {j : Fin 2 | σ.symm j < σ.symm 0}) -
        testGame.charFun {j : Fin 2 | σ.symm j < σ.symm 0} = 1 := by
      rw [hP0, testGame_insert_zero_empty, testGame.empty, sub_zero]
    have hP1 : {j : Fin 2 | σ.symm j < σ.symm 1} = {0} := by
      rw [hs1]
      ext j
      cases fin_two_cases j with
      | inl hj0 =>
        subst hj0
        simp [hs0]
      | inr hj1 =>
        subst hj1
        simp [hs1]
    have hm1 : testGame.charFun (insert 1 {j : Fin 2 | σ.symm j < σ.symm 1}) -
        testGame.charFun {j : Fin 2 | σ.symm j < σ.symm 1} = 2 := by
      rw [hP1, testGame_insert_one_zero, testGame_single_zero]
      norm_num
    have heff : (1 : ℝ) + 2 = 3 := by norm_num
    have hle0 : (1 : ℝ) ≤ 1 := by norm_num
    have hle1 : (1 : ℝ) ≤ 2 := by norm_num
    exact core_of_marg_values hm0 hm1 heff hle0 hle1
  | inr ho =>
    have hs0 : σ.symm 0 = 1 := Fin.ext_iff.mpr (by simpa using ho)
    have h1ne : σ.symm 1 ≠ σ.symm 0 := fun h =>
      fin_one_ne_zero (Equiv.injective σ.symm h)
    have hs1 : σ.symm 1 = 0 := by
      cases fin_two_cases (σ.symm 1) with
      | inl h => exact h
      | inr h => exact False.elim (h1ne (h.trans hs0.symm))
    have hP0 : {j : Fin 2 | σ.symm j < σ.symm 0} = {1} := by
      rw [hs0]
      ext j
      cases fin_two_cases j with
      | inl hj0 =>
        subst hj0
        simp [hs0]
      | inr hj1 =>
        subst hj1
        simp [hs1]
    have hm0 : testGame.charFun (insert 0 {j : Fin 2 | σ.symm j < σ.symm 0}) -
        testGame.charFun {j : Fin 2 | σ.symm j < σ.symm 0} = 2 := by
      rw [hP0, testGame_insert_zero_one, testGame_single_one]
      norm_num
    have hP1 : {j : Fin 2 | σ.symm j < σ.symm 1} = ∅ := by
      rw [hs1]
      ext j
      simp
    have hm1 : testGame.charFun (insert 1 {j : Fin 2 | σ.symm j < σ.symm 1}) -
        testGame.charFun {j : Fin 2 | σ.symm j < σ.symm 1} = 1 := by
      rw [hP1, testGame_insert_one_empty, testGame.empty, sub_zero]
    have heff : (2 : ℝ) + 1 = 3 := by norm_num
    have hle0 : (1 : ℝ) ≤ 2 := by norm_num
    have hle1 : (1 : ℝ) ≤ 1 := by norm_num
    exact core_of_marg_values hm0 hm1 heff hle0 hle1

/-- The test game is convex. -/
example : ∀ S T : Set (Fin 2),
    testGame.charFun S + testGame.charFun T ≤
      testGame.charFun (S ∪ T) + testGame.charFun (S ∩ T) := by
  exact convex_of_marginal_vectors_mem_core testGame testGame_mem_core

/-- The theorem on the non-degenerate instance of singletons. -/
example : testGame.charFun {(0 : Fin 2)} + testGame.charFun {(1 : Fin 2)} ≤
    testGame.charFun ({0, 1} : Set (Fin 2)) + testGame.charFun (∅ : Set (Fin 2)) := by
  have h := convex_of_marginal_vectors_mem_core testGame testGame_mem_core {(0 : Fin 2)}
    {(1 : Fin 2)}
  have hunion : ({0} : Set (Fin 2)) ∪ ({1} : Set (Fin 2)) = ({0, 1} : Set (Fin 2)) := by
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
  have hinter : ({0} : Set (Fin 2)) ∩ ({1} : Set (Fin 2)) = (∅ : Set (Fin 2)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.notMem_empty]
    cases fin_two_cases x with
    | inl hx0 =>
      subst hx0
      simp
    | inr hx1 =>
      subst hx1
      simp
  rwa [hunion, hinter] at h

/-- The singleton instance is strict, so not vacuous. -/
example : testGame.charFun {(0 : Fin 2)} + testGame.charFun {(1 : Fin 2)} <
    testGame.charFun ({0, 1} : Set (Fin 2)) + testGame.charFun (∅ : Set (Fin 2)) := by
  have h01 : testGame.charFun ({0, 1} : Set (Fin 2)) = 3 := by
    simp [testGame_charFun, testWorth]
  rw [testGame_single_zero, testGame_single_one, testGame.empty, h01]
  norm_num

end MathlibExtTest.GameTheory.MarginalVectorsCoreConvex
