/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.ReedSolomonCosetFolding
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.ComputeDegree

/-!
# Tests for Reed–Solomon folding over multiplicative cosets

Over `ZMod 5` with `a = 2`, `N = 2`, `g = 1` and `ω = 2` (a primitive fourth root),
we specialize `coset_folding`: distinctness and counts of both cosets, the fiber above
`1`, both code dimensions, and reconstruction, inverse-DFT values and
folding of the codeword `X ^ 3 + X + 1` of dimension `4`. At `k = 1 < N` we check
the components, uniqueness and fold of `X + 3`, including the fold values by computation.
Over `ZMod 13` with `a = 2`, `N = 3`, `g = 2` and `ω = 4` (a primitive sixth root),
`g` lies outside `⟨ω⟩`, so the coset is proper; we check its counts, fiber,
dimensions and the folding of a codeword at `k = 2 < N`.
-/

namespace CSLibExtTest.ComputerScience.ReedSolomonCosetFolding

open Cslib.CodingTheory.ReedSolomon

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- `2` is a primitive fourth root of unity in `ZMod 5`. -/
theorem prim_two : IsPrimitiveRoot (2 : ZMod 5) 4 := by
  rw [IsPrimitiveRoot.iff (by decide : 0 < 4)]
  refine ⟨by decide, fun l h0 h4 => ?_⟩
  have : l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases this with rfl | rfl | rfl <;> decide

/-- The folding statement at `a = 2`, `N = 2` over `ZMod 5`. -/
private theorem folding :
    let α := cosetPoints 2 2 (1 : ZMod 5) 2
    let β := poweredCosetPoints 2 2 (1 : ZMod 5) 2
    Function.Injective α ∧
    (Set.range α).ncard = 2 * 2 ∧
    Function.Injective β ∧
    Set.range β = (fun x : ZMod 5 ↦ x ^ 2) '' Set.range α ∧
    (Set.range β).ncard = 2 ∧
    (∀ y ∈ Set.range α,
      Function.Injective (fun j : Fin 2 ↦ y * 2 ^ (j.val * 2)) ∧
      {x : ZMod 5 | x ∈ Set.range α ∧ x ^ 2 = y ^ 2} =
        Set.range (fun j : Fin 2 ↦ y * 2 ^ (j.val * 2))) ∧
    (∀ k : ℕ, k ≤ 2 →
      Module.finrank (ZMod 5) (code α (2 * k)) = 2 * k ∧
      Module.finrank (ZMod 5) (code β k) = k) ∧
    ∀ f : Fin (2 * 2) → ZMod 5,
      let c := cosetComponents 2 2 (1 : ZMod 5) 2 f
      (∀ r, (c r).degree < 2) ∧
      (∀ i, f i = ∑ r : Fin 2, α i ^ r.val * (c r).eval (α i ^ 2)) ∧
      (∀ (i : Fin 2) (r : Fin 2),
        (c r).eval (β i) = (2 : ZMod 5)⁻¹ * ∑ j : Fin 2,
          (α (finProdFinEquiv (j, i)) ^ r.val)⁻¹ * f (finProdFinEquiv (j, i))) ∧
      (∀ q : Fin 2 → Polynomial (ZMod 5),
        (∀ r, (q r).degree < 2) →
        (∀ i, f i = ∑ r : Fin 2, α i ^ r.val * (q r).eval (α i ^ 2)) → q = c) ∧
      (∀ k : ℕ, k ≤ 2 → f ∈ code α (2 * k) →
        (∀ r, (c r).degree < k) ∧
        ∀ z : ZMod 5, cosetFold 2 2 (1 : ZMod 5) 2 f z ∈ code β k) :=
  coset_folding 2 2 (by decide) (by decide) (1 : ZMod 5) 2 (by decide) prim_two

/-- The four coset points are distinct. -/
theorem inj_alpha : Function.Injective (cosetPoints 2 2 (1 : ZMod 5) 2) :=
  folding.1

/-- The coset has `2 * 2` points. -/
theorem card_alpha :
    (Set.range (cosetPoints 2 2 (1 : ZMod 5) 2)).ncard = 2 * 2 :=
  folding.2.1

/-- The two powered coset points are distinct. -/
theorem inj_beta :
    Function.Injective (poweredCosetPoints 2 2 (1 : ZMod 5) 2) :=
  folding.2.2.1

/-- The powered coset is the squaring image of the coset. -/
theorem image_beta : Set.range (poweredCosetPoints 2 2 (1 : ZMod 5) 2)
    = (fun x : ZMod 5 ↦ x ^ 2) '' Set.range (cosetPoints 2 2 (1 : ZMod 5) 2) :=
  folding.2.2.2.1

/-- The powered coset has `2` points. -/
theorem card_beta :
    (Set.range (poweredCosetPoints 2 2 (1 : ZMod 5) 2)).ncard = 2 :=
  folding.2.2.2.2.1

/-- Direct computation confirms the coset points are distinct. -/
theorem inj_alpha_decide :
    Function.Injective (cosetPoints 2 2 (1 : ZMod 5) 2) := by
  decide

/-- Direct computation confirms the powered coset points are distinct. -/
theorem inj_beta_decide :
    Function.Injective (poweredCosetPoints 2 2 (1 : ZMod 5) 2) := by
  decide

/-- Coset points evaluate as expected. -/
theorem alpha_vals : cosetPoints 2 2 (1 : ZMod 5) 2 ⟨0, by decide⟩ = 1 ∧
    cosetPoints 2 2 (1 : ZMod 5) 2 ⟨1, by decide⟩ = 2 ∧
    cosetPoints 2 2 (1 : ZMod 5) 2 ⟨2, by decide⟩ = 4 ∧
    cosetPoints 2 2 (1 : ZMod 5) 2 ⟨3, by decide⟩ = 3 := by
  decide

/-- Powered coset points evaluate as expected. -/
theorem beta_vals : poweredCosetPoints 2 2 (1 : ZMod 5) 2 ⟨0, by decide⟩ = 1 ∧
    poweredCosetPoints 2 2 (1 : ZMod 5) 2 ⟨1, by decide⟩ = 4 := by
  decide

/-- The fiber above `1` has two distinct points. -/
theorem fiber_one_inj : Function.Injective
    (fun j : Fin 2 ↦ (1 : ZMod 5) * 2 ^ (j.val * 2)) := by
  have hmem : (1 : ZMod 5) ∈ Set.range (cosetPoints 2 2 (1 : ZMod 5) 2) :=
    ⟨⟨0, by decide⟩, by decide⟩
  exact (folding.2.2.2.2.2.1 _ hmem).1

/-- The fiber above `1` is the squaring fiber. -/
theorem fiber_one_eq : {x : ZMod 5 | x ∈ Set.range (cosetPoints 2 2 (1 : ZMod 5) 2)
    ∧ x ^ 2 = (1 : ZMod 5) ^ 2}
    = Set.range (fun j : Fin 2 ↦ (1 : ZMod 5) * 2 ^ (j.val * 2)) := by
  have hmem : (1 : ZMod 5) ∈ Set.range (cosetPoints 2 2 (1 : ZMod 5) 2) :=
    ⟨⟨0, by decide⟩, by decide⟩
  exact (folding.2.2.2.2.2.1 _ hmem).2

/-- Code dimensions at the test instance. -/
theorem dim_codes : Module.finrank (ZMod 5)
      (code (cosetPoints 2 2 (1 : ZMod 5) 2) (2 * 2)) = 2 * 2 ∧
    Module.finrank (ZMod 5) (code (poweredCosetPoints 2 2 (1 : ZMod 5) 2) 2) = 2 :=
  folding.2.2.2.2.2.2.1 2 le_rfl

/-- A test polynomial of degree `3`. -/
noncomputable def testPoly : Polynomial (ZMod 5) :=
  Polynomial.X ^ 3 + Polynomial.X + 1

/-- Its degree is below `2 * 2`. -/
theorem testPoly_deg : testPoly.degree < 2 * 2 := by
  have hle : testPoly.degree ≤ 3 := by
    change (Polynomial.X ^ 3 + Polynomial.X + 1 : Polynomial (ZMod 5)).degree ≤ 3
    compute_degree
  refine lt_of_le_of_lt hle (by exact_mod_cast (by decide : 3 < 2 * 2))

/-- The test word, a codeword of dimension `2 * 2`. -/
noncomputable def testWord : Fin (2 * 2) → ZMod 5 :=
  encode (cosetPoints 2 2 (1 : ZMod 5) 2) testPoly

/-- It is a codeword of dimension `2 * 2`. -/
theorem testWord_mem :
    testWord ∈ code (cosetPoints 2 2 (1 : ZMod 5) 2) (2 * 2) :=
  encode_mem_code _ testPoly_deg

/-- Its components have degree `< 2`. -/
theorem testWord_comp_deg (r : Fin 2) :
    (cosetComponents 2 2 (1 : ZMod 5) 2 testWord r).degree < 2 :=
  ((folding.2.2.2.2.2.2.2 testWord).2.2.2.2 2 le_rfl testWord_mem).1 r

/-- It is recovered from its components. -/
theorem testWord_recon (i : Fin (2 * 2)) : testWord i = ∑ r : Fin 2,
    (cosetPoints 2 2 (1 : ZMod 5) 2 i) ^ r.val
    * (cosetComponents 2 2 (1 : ZMod 5) 2 testWord r).eval
      ((cosetPoints 2 2 (1 : ZMod 5) 2 i) ^ 2) :=
  ((folding.2.2.2.2.2.2.2 testWord).2.1 i)

/-- Its component values are the inverse DFT on each fiber. -/
theorem testWord_dft (i : Fin 2) (r : Fin 2) :
    (cosetComponents 2 2 (1 : ZMod 5) 2 testWord r).eval
      (poweredCosetPoints 2 2 (1 : ZMod 5) 2 i)
    = (2 : ZMod 5)⁻¹ * ∑ j : Fin 2,
      ((cosetPoints 2 2 (1 : ZMod 5) 2 (finProdFinEquiv (j, i))) ^ r.val)⁻¹
      * testWord (finProdFinEquiv (j, i)) :=
  ((folding.2.2.2.2.2.2.2 testWord).2.2.1 i r)

/-- Its fold is a codeword of dimension `2`. -/
theorem testWord_fold (z : ZMod 5) : cosetFold 2 2 (1 : ZMod 5) 2 testWord z
    ∈ code (poweredCosetPoints 2 2 (1 : ZMod 5) 2) 2 :=
  (((folding.2.2.2.2.2.2.2 testWord).2.2.2.2 2 le_rfl testWord_mem).2 z)

/-- Components of the zero word vanish, by uniqueness of components. -/
theorem zero_components (r : Fin 2) :
    cosetComponents 2 2 (1 : ZMod 5) 2 0 r = 0 := by
  have huniq := (folding.2.2.2.2.2.2.2 0).2.2.2.1
  have hq := huniq 0
    (fun r => by
      rw [Pi.zero_apply, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe 2)
    (fun i => by
      simp only [Pi.zero_apply, Polynomial.eval_zero, mul_zero,
        Finset.sum_const_zero])
  exact (congrFun hq r).symm

/-- A test polynomial of degree `1` for the `k = 1` case. -/
noncomputable def testPoly2 : Polynomial (ZMod 5) :=
  Polynomial.X + 3

/-- Its degree is below `2 * 1`. -/
theorem testPoly2_deg : testPoly2.degree < 2 * 1 := by
  have hle : testPoly2.degree ≤ 1 := by
    change (Polynomial.X + 3 : Polynomial (ZMod 5)).degree ≤ 1
    compute_degree
  refine lt_of_le_of_lt hle (by exact_mod_cast (by decide : 1 < 2 * 1))

/-- The test word at `k = 1`, a codeword of dimension `2 * 1`. -/
noncomputable def testWord2 : Fin (2 * 2) → ZMod 5 :=
  encode (cosetPoints 2 2 (1 : ZMod 5) 2) testPoly2

/-- It is a codeword of dimension `2 * 1`. -/
theorem testWord2_mem :
    testWord2 ∈ code (cosetPoints 2 2 (1 : ZMod 5) 2) (2 * 1) :=
  encode_mem_code _ testPoly2_deg

/-- Its components have degree `< 1`. -/
theorem testWord2_comp_deg (r : Fin 2) :
    (cosetComponents 2 2 (1 : ZMod 5) 2 testWord2 r).degree < 1 :=
  (((folding.2.2.2.2.2.2.2 testWord2).2.2.2.2 1 (by decide) testWord2_mem).1 r)

/-- Its fold is a codeword of dimension `1`. -/
theorem testWord2_fold (z : ZMod 5) : cosetFold 2 2 (1 : ZMod 5) 2 testWord2 z
    ∈ code (poweredCosetPoints 2 2 (1 : ZMod 5) 2) 1 :=
  (((folding.2.2.2.2.2.2.2 testWord2).2.2.2.2 1 (by decide) testWord2_mem).2 z)

/-- Its fold takes the values `3 + z` on both powered points. -/
theorem testWord2_fold_vals (z : ZMod 5) :
    cosetFold 2 2 (1 : ZMod 5) 2 testWord2 z 0 = 3 + z ∧
    cosetFold 2 2 (1 : ZMod 5) 2 testWord2 z 1 = 3 + z := by
  have hdft := (folding.2.2.2.2.2.2.2 testWord2).2.2.1
  have e000 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))
      = (⟨0, by decide⟩ : Fin (2 * 2)) := rfl
  have e100 : finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))
      = (⟨2, by decide⟩ : Fin (2 * 2)) := rfl
  have e001 : finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))
      = (⟨1, by decide⟩ : Fin (2 * 2)) := rfl
  have e101 : finProdFinEquiv ((1 : Fin 2), (1 : Fin 2))
      = (⟨3, by decide⟩ : Fin (2 * 2)) := rfl
  have a0 : cosetPoints 2 2 (1 : ZMod 5) 2 ⟨0, by decide⟩ = 1 := by decide
  have a1 : cosetPoints 2 2 (1 : ZMod 5) 2 ⟨1, by decide⟩ = 2 := by decide
  have a2 : cosetPoints 2 2 (1 : ZMod 5) 2 ⟨2, by decide⟩ = 4 := by decide
  have a3 : cosetPoints 2 2 (1 : ZMod 5) 2 ⟨3, by decide⟩ = 3 := by decide
  have w0 : testWord2 ⟨0, by decide⟩ = 4 := by
    simp only [testWord2, encode, testPoly2, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_ofNat, a0]
    decide
  have w1 : testWord2 ⟨1, by decide⟩ = 0 := by
    simp only [testWord2, encode, testPoly2, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_ofNat, a1]
    decide
  have w2 : testWord2 ⟨2, by decide⟩ = 2 := by
    simp only [testWord2, encode, testPoly2, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_ofNat, a2]
    decide
  have w3 : testWord2 ⟨3, by decide⟩ = 1 := by
    simp only [testWord2, encode, testPoly2, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_ofNat, a3]
    decide
  have inv2 : (2 : ZMod 5)⁻¹ = 3 := by
    refine mul_right_cancel₀ (by decide : (2 : ZMod 5) ≠ 0) ?_
    rw [inv_mul_cancel₀ (by decide : (2 : ZMod 5) ≠ 0)]
    decide
  have inv4 : (4 : ZMod 5)⁻¹ = 4 := by
    refine mul_right_cancel₀ (by decide : (4 : ZMod 5) ≠ 0) ?_
    rw [inv_mul_cancel₀ (by decide : (4 : ZMod 5) ≠ 0)]
    decide
  have inv3 : (3 : ZMod 5)⁻¹ = 2 := by
    refine mul_right_cancel₀ (by decide : (3 : ZMod 5) ≠ 0) ?_
    rw [inv_mul_cancel₀ (by decide : (3 : ZMod 5) ≠ 0)]
    decide
  have e0 : (0 : Fin 2).val = 0 := rfl
  have e1 : (1 : Fin 2).val = 1 := rfl
  have v00 : (cosetComponents 2 2 (1 : ZMod 5) 2 testWord2 0).eval
      (poweredCosetPoints 2 2 (1 : ZMod 5) 2 0) = 3 := by
    rw [hdft, Fin.sum_univ_two]
    simp only [e000, e100, a0, a2, w0, w2, e0, pow_zero, inv_one, inv2]
    decide
  have v10 : (cosetComponents 2 2 (1 : ZMod 5) 2 testWord2 1).eval
      (poweredCosetPoints 2 2 (1 : ZMod 5) 2 0) = 1 := by
    rw [hdft, Fin.sum_univ_two]
    simp only [e000, e100, a0, a2, w0, w2, e1, pow_one, inv_one, inv2, inv4]
    decide
  have v01 : (cosetComponents 2 2 (1 : ZMod 5) 2 testWord2 0).eval
      (poweredCosetPoints 2 2 (1 : ZMod 5) 2 1) = 3 := by
    rw [hdft, Fin.sum_univ_two]
    simp only [e001, e101, a1, a3, w1, w3, e0, pow_zero, inv_one, inv2]
    decide
  have v11 : (cosetComponents 2 2 (1 : ZMod 5) 2 testWord2 1).eval
      (poweredCosetPoints 2 2 (1 : ZMod 5) 2 1) = 1 := by
    rw [hdft, Fin.sum_univ_two]
    simp only [e001, e101, a1, a3, w1, w3, e1, pow_one, inv2, inv3]
    decide
  simp only [cosetFold, Fin.sum_univ_two, v00, v10, v01, v11, e0, e1,
    pow_zero, pow_one, one_mul, mul_one]
  trivial

/-- The components of `testWord2` are the constants `3` and `1`, by uniqueness. -/
theorem testWord2_unique :
    cosetComponents 2 2 (1 : ZMod 5) 2 testWord2 0 = Polynomial.C 3 ∧
    cosetComponents 2 2 (1 : ZMod 5) 2 testWord2 1 = Polynomial.C 1 := by
  have huniq := (folding.2.2.2.2.2.2.2 testWord2).2.2.2.1
  have h10 : ¬ (1 : Fin 2) = 0 := by decide
  have hq := huniq
    (fun r : Fin 2 => if r = 0 then Polynomial.C (3 : ZMod 5) else Polynomial.C 1)
    (fun r => by
      by_cases hr : r = 0
      · subst hr
        simp only [ite_true]
        exact lt_of_lt_of_le Polynomial.degree_C_lt (by decide)
      · simp only [hr, ite_false]
        exact lt_of_lt_of_le Polynomial.degree_C_lt (by decide))
    (fun i => by
      have e0 : (0 : Fin 2).val = 0 := rfl
      have e1 : (1 : Fin 2).val = 1 := rfl
      rw [Fin.sum_univ_two]
      simp only [testWord2, encode, testPoly2, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_ofNat, Polynomial.eval_C, ite_true, h10,
        ite_false, e0, e1, pow_zero, pow_one, one_mul, mul_one, add_comm])
  have e0 := congrFun hq 0
  have e1 := congrFun hq 1
  simp only [ite_true] at e0
  simp only [h10, ite_false] at e1
  exact ⟨e0.symm, e1.symm⟩

instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- `4` is a primitive sixth root of unity in `ZMod 13`. -/
theorem prim_four : IsPrimitiveRoot (4 : ZMod 13) 6 := by
  rw [IsPrimitiveRoot.iff (by decide : 0 < 6)]
  refine ⟨by decide, fun l h0 h6 => ?_⟩
  have : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

/-- The folding statement at `a = 2`, `N = 3` over `ZMod 13`. -/
private theorem folding13 :
    let α := cosetPoints 2 3 (2 : ZMod 13) 4
    let β := poweredCosetPoints 2 3 (2 : ZMod 13) 4
    Function.Injective α ∧
    (Set.range α).ncard = 2 * 3 ∧
    Function.Injective β ∧
    Set.range β = (fun x : ZMod 13 ↦ x ^ 2) '' Set.range α ∧
    (Set.range β).ncard = 3 ∧
    (∀ y ∈ Set.range α,
      Function.Injective (fun j : Fin 2 ↦ y * 4 ^ (j.val * 3)) ∧
      {x : ZMod 13 | x ∈ Set.range α ∧ x ^ 2 = y ^ 2} =
        Set.range (fun j : Fin 2 ↦ y * 4 ^ (j.val * 3))) ∧
    (∀ k : ℕ, k ≤ 3 →
      Module.finrank (ZMod 13) (code α (2 * k)) = 2 * k ∧
      Module.finrank (ZMod 13) (code β k) = k) ∧
    ∀ f : Fin (2 * 3) → ZMod 13,
      let c := cosetComponents 2 3 (2 : ZMod 13) 4 f
      (∀ r, (c r).degree < 3) ∧
      (∀ i, f i = ∑ r : Fin 2, α i ^ r.val * (c r).eval (α i ^ 2)) ∧
      (∀ (i : Fin 3) (r : Fin 2),
        (c r).eval (β i) = (2 : ZMod 13)⁻¹ * ∑ j : Fin 2,
          (α (finProdFinEquiv (j, i)) ^ r.val)⁻¹ * f (finProdFinEquiv (j, i))) ∧
      (∀ q : Fin 2 → Polynomial (ZMod 13),
        (∀ r, (q r).degree < 3) →
        (∀ i, f i = ∑ r : Fin 2, α i ^ r.val * (q r).eval (α i ^ 2)) → q = c) ∧
      (∀ k : ℕ, k ≤ 3 → f ∈ code α (2 * k) →
        (∀ r, (c r).degree < k) ∧
        ∀ z : ZMod 13, cosetFold 2 3 (2 : ZMod 13) 4 f z ∈ code β k) :=
  coset_folding 2 3 (by decide) (by decide) (2 : ZMod 13) 4 (by decide) prim_four

/-- The six coset points are distinct. -/
theorem inj_alpha13 : Function.Injective (cosetPoints 2 3 (2 : ZMod 13) 4) :=
  folding13.1

/-- The coset has `2 * 3` points. -/
theorem card_alpha13 :
    (Set.range (cosetPoints 2 3 (2 : ZMod 13) 4)).ncard = 2 * 3 :=
  folding13.2.1

/-- The three powered coset points are distinct. -/
theorem inj_beta13 :
    Function.Injective (poweredCosetPoints 2 3 (2 : ZMod 13) 4) :=
  folding13.2.2.1

/-- The powered coset is the squaring image of the coset. -/
theorem image_beta13 : Set.range (poweredCosetPoints 2 3 (2 : ZMod 13) 4)
    = (fun x : ZMod 13 ↦ x ^ 2) '' Set.range (cosetPoints 2 3 (2 : ZMod 13) 4) :=
  folding13.2.2.2.1

/-- The powered coset has `3` points. -/
theorem card_beta13 :
    (Set.range (poweredCosetPoints 2 3 (2 : ZMod 13) 4)).ncard = 3 :=
  folding13.2.2.2.2.1

/-- Coset points evaluate as expected. -/
theorem alpha13_vals : cosetPoints 2 3 (2 : ZMod 13) 4 ⟨0, by decide⟩ = 2 ∧
    cosetPoints 2 3 (2 : ZMod 13) 4 ⟨1, by decide⟩ = 8 ∧
    cosetPoints 2 3 (2 : ZMod 13) 4 ⟨2, by decide⟩ = 6 ∧
    cosetPoints 2 3 (2 : ZMod 13) 4 ⟨3, by decide⟩ = 11 ∧
    cosetPoints 2 3 (2 : ZMod 13) 4 ⟨4, by decide⟩ = 5 ∧
    cosetPoints 2 3 (2 : ZMod 13) 4 ⟨5, by decide⟩ = 7 := by
  decide

/-- Powered coset points evaluate as expected. -/
theorem beta13_vals : poweredCosetPoints 2 3 (2 : ZMod 13) 4 ⟨0, by decide⟩ = 4 ∧
    poweredCosetPoints 2 3 (2 : ZMod 13) 4 ⟨1, by decide⟩ = 12 ∧
    poweredCosetPoints 2 3 (2 : ZMod 13) 4 ⟨2, by decide⟩ = 10 := by
  decide

/-- `1` lies in `⟨ω⟩`. -/
theorem one_mem_powers13 :
    (1 : ZMod 13) ∈ Set.range (fun i : Fin 6 ↦ (4 : ZMod 13) ^ i.val) :=
  ⟨⟨0, by decide⟩, by decide⟩

/-- `1` lies outside the coset, so the coset is proper. -/
theorem proper_coset13 :
    (1 : ZMod 13) ∉ Set.range (cosetPoints 2 3 (2 : ZMod 13) 4) := by
  decide

/-- The fiber above `4` (through the point `2`) has two distinct points. -/
theorem fiber13_inj : Function.Injective
    (fun j : Fin 2 ↦ (2 : ZMod 13) * 4 ^ (j.val * 3)) := by
  have hmem : (2 : ZMod 13) ∈ Set.range (cosetPoints 2 3 (2 : ZMod 13) 4) :=
    ⟨⟨0, by decide⟩, by decide⟩
  exact (folding13.2.2.2.2.2.1 _ hmem).1

/-- The fiber above `4` (through the point `2`) is the squaring fiber. -/
theorem fiber13_eq : {x : ZMod 13 | x ∈ Set.range (cosetPoints 2 3 (2 : ZMod 13) 4)
    ∧ x ^ 2 = (2 : ZMod 13) ^ 2}
    = Set.range (fun j : Fin 2 ↦ (2 : ZMod 13) * 4 ^ (j.val * 3)) := by
  have hmem : (2 : ZMod 13) ∈ Set.range (cosetPoints 2 3 (2 : ZMod 13) 4) :=
    ⟨⟨0, by decide⟩, by decide⟩
  exact (folding13.2.2.2.2.2.1 _ hmem).2

/-- Code dimensions at `k = 2`. -/
theorem dim_codes13 : Module.finrank (ZMod 13)
      (code (cosetPoints 2 3 (2 : ZMod 13) 4) (2 * 2)) = 2 * 2 ∧
    Module.finrank (ZMod 13) (code (poweredCosetPoints 2 3 (2 : ZMod 13) 4) 2) = 2 :=
  folding13.2.2.2.2.2.2.1 2 (by decide)

/-- A test polynomial of degree `3`. -/
noncomputable def testPoly13 : Polynomial (ZMod 13) :=
  Polynomial.X ^ 3 + Polynomial.X + 1

/-- Its degree is below `2 * 2`. -/
theorem testPoly13_deg : testPoly13.degree < 2 * 2 := by
  have hle : testPoly13.degree ≤ 3 := by
    change (Polynomial.X ^ 3 + Polynomial.X + 1 : Polynomial (ZMod 13)).degree ≤ 3
    compute_degree
  refine lt_of_le_of_lt hle (by exact_mod_cast (by decide : 3 < 2 * 2))

/-- The test word, a codeword of dimension `2 * 2`. -/
noncomputable def testWord13 : Fin (2 * 3) → ZMod 13 :=
  encode (cosetPoints 2 3 (2 : ZMod 13) 4) testPoly13

/-- It is a codeword of dimension `2 * 2`. -/
theorem testWord13_mem :
    testWord13 ∈ code (cosetPoints 2 3 (2 : ZMod 13) 4) (2 * 2) :=
  encode_mem_code _ testPoly13_deg

/-- Its components have degree `< 2`. -/
theorem testWord13_comp_deg (r : Fin 2) :
    (cosetComponents 2 3 (2 : ZMod 13) 4 testWord13 r).degree < 2 :=
  (((folding13.2.2.2.2.2.2.2 testWord13).2.2.2.2 2 (by decide) testWord13_mem).1 r)

/-- Its fold is a codeword of dimension `2`. -/
theorem testWord13_fold (z : ZMod 13) : cosetFold 2 3 (2 : ZMod 13) 4 testWord13 z
    ∈ code (poweredCosetPoints 2 3 (2 : ZMod 13) 4) 2 :=
  (((folding13.2.2.2.2.2.2.2 testWord13).2.2.2.2 2 (by decide) testWord13_mem).2 z)

end CSLibExtTest.ComputerScience.ReedSolomonCosetFolding
