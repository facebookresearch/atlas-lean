/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodesDefs
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodes

open Polynomial
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MaximumLikelihoodDecodingOfReedSolomonCodesInstance) :
    maximumLikelihoodDecodingOfReedSolomonCodesDec (bitEncode i) = true ↔
      WellFormed i ∧ MaximumLikelihoodDecodingOfReedSolomonCodesFeasible i := by
  simp [maximumLikelihoodDecodingOfReedSolomonCodesDec, bitDecode_bitEncode]

/-- The defining polynomial `X` (bits `0, 1`), so the field is `ZMod 2` itself; points and
target are `1`-bit vectors, with degree bound `1` and bound `w`. -/
private abbrev overF2 (ps ys : List (List Bool)) (w : ℕ) :
    MaximumLikelihoodDecodingOfReedSolomonCodesInstance := ([false, true], ps, 1, ys, w)

/-- The defining polynomial of `overF2` is `X`. -/
private theorem modulus_overF2 (ps ys : List (List Bool)) (w : ℕ) :
    modulus (overF2 ps ys w) = X := by
  simp [modulus, bit, Finset.sum_range_succ, Polynomial.monomial_one_one_eq_X]

/-- `X` is irreducible. -/
private theorem irreducible_overF2 (ps ys : List (List Bool)) (w : ℕ) :
    Irreducible (modulus (overF2 ps ys w)) := by
  rw [modulus_overF2]
  exact Polynomial.irreducible_X

/-- Every instance over `X` with a single point is feasible: the zero codeword is within
distance `1` of every target. -/
private theorem one_point_feasible (y : List (List Bool)) :
    MaximumLikelihoodDecodingOfReedSolomonCodesFeasible (overF2 [[false]] y 1) := by
  refine ⟨irreducible_overF2 _ _ _, 0, Submodule.zero_mem _, ?_⟩
  exact (hammingDist_le_card_fintype).trans (by simp)

/-- The decision problem accepts the encoding of the one-point instance with target `(1)`. -/
example : maximumLikelihoodDecodingOfReedSolomonCodesDec
    (bitEncode (overF2 [[false]] [[true]] 1)) = true := by
  have hw : WellFormed (overF2 [[false]] [[true]] 1) := by
    refine ⟨by decide, by decide, irreducible_overF2 _ _ _, ?_⟩
    decide
  simp [maximumLikelihoodDecodingOfReedSolomonCodesDec, bitDecode_bitEncode, hw,
    one_point_feasible]

/-- The defining polynomial `1 + X + X²` (bits `1, 1, 1`), so the field has four elements; the
three points `0, 1, α` (with `α` the root of `f`), degree bound `1` (constant codewords), the
target `(0, 1, α)` and bound `w`. -/
private abbrev overF4 (w : ℕ) : MaximumLikelihoodDecodingOfReedSolomonCodesInstance :=
  ([true, true, true], [[false, false], [true, false], [false, true]], 1,
    [[false, false], [true, false], [false, true]], w)

/-- The defining polynomial of `overF4` is `X² + X + 1`. -/
private theorem modulus_overF4 (w : ℕ) : modulus (overF4 w) = X ^ 2 + X + 1 := by
  simp [modulus, bit, Finset.sum_range_succ, Polynomial.monomial_one_right_eq_X_pow]
  ring

/-- `X² + X + 1` has degree `2` over `ZMod 2`. -/
private theorem natDegree_overF4 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
  compute_degree!

/-- `X² + X + 1` is irreducible over `ZMod 2`: it has degree `2` and no root. -/
private theorem irreducible_overF4 (w : ℕ) : Irreducible (modulus (overF4 w)) := by
  rw [modulus_overF4]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_overF4]
    decide
  · intro x
    rw [Polynomial.IsRoot.def]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    fin_cases x <;> decide

/-- The root `α` of `X² + X + 1` lies in neither `0` nor `1`, since `X - c` has degree `1`. -/
private theorem root_ne_of (w : ℕ) (c : ZMod 2) :
    AdjoinRoot.root (modulus (overF4 w)) ≠ AdjoinRoot.of (modulus (overF4 w)) c := by
  intro h
  rw [← AdjoinRoot.mk_X, ← AdjoinRoot.mk_C, AdjoinRoot.mk_eq_mk] at h
  have := Polynomial.natDegree_le_of_dvd h (Polynomial.X_sub_C_ne_zero c)
  rw [modulus_overF4, natDegree_overF4, Polynomial.natDegree_X_sub_C] at this
  omega

/-- The target of `overF4` is `(0, 1, α)`. -/
private theorem target_overF4 (w : ℕ) :
    target (overF4 w) (0 : Fin 3) = 0 ∧ target (overF4 w) (1 : Fin 3) = 1 ∧
      target (overF4 w) (2 : Fin 3) = AdjoinRoot.root (modulus (overF4 w)) := by
  simp [target, toField, bit, Finset.sum_range_succ]

/-- At bound `1` the instance over `1 + X + X²` is a well-formed no-instance: every codeword is
constant, and a constant agrees with at most one of the distinct entries `0, 1, α`. -/
example : WellFormed (overF4 1) ∧
    maximumLikelihoodDecodingOfReedSolomonCodesDec (bitEncode (overF4 1)) = false := by
  have hw : WellFormed (overF4 1) := by
    refine ⟨by decide, by decide, irreducible_overF4 _, ?_⟩
    decide
  refine ⟨hw, ?_⟩
  have hinf : ¬ MaximumLikelihoodDecodingOfReedSolomonCodesFeasible (overF4 1) := by
    rintro ⟨hf, c, hc, hd⟩
    have : Fact (Irreducible (modulus (overF4 1))) := ⟨hf⟩
    obtain ⟨p, hp, rfl⟩ := Cslib.CodingTheory.ReedSolomon.mem_code.1 hc
    obtain ⟨t0, t1, t2⟩ := target_overF4 1
    have h01 : (0 : AdjoinRoot (modulus (overF4 1))) ≠ 1 := zero_ne_one
    have h02 : (0 : AdjoinRoot (modulus (overF4 1))) ≠ AdjoinRoot.root _ := by
      have := root_ne_of 1 0
      rw [map_zero] at this
      exact this.symm
    have h12 : (1 : AdjoinRoot (modulus (overF4 1))) ≠ AdjoinRoot.root _ := by
      have := root_ne_of 1 1
      rw [map_one] at this
      exact this.symm
    have hconst : ∀ j, Cslib.CodingTheory.ReedSolomon.encode (points (overF4 1)) p j =
        p.coeff 0 := by
      intro j
      have hp0 : p.degree ≤ 0 := Nat.WithBot.lt_one_iff_le_zero.mp (by exact_mod_cast hp)
      rw [Polynomial.eq_C_of_degree_le_zero hp0]
      simp [Cslib.CodingTheory.ReedSolomon.encode]
    set a := p.coeff 0
    have two : ∃ j k : Fin 3, j ≠ k ∧ a ≠ target (overF4 1) j ∧ a ≠ target (overF4 1) k := by
      by_cases ha0 : a = 0
      · exact ⟨1, 2, by decide, by rw [t1, ha0]; exact h01, by rw [t2, ha0]; exact h02⟩
      · by_cases ha1 : a = 1
        · exact ⟨0, 2, by decide, by rw [t0]; exact ha0, by rw [t2, ha1]; exact h12⟩
        · exact ⟨0, 1, by decide, by rw [t0]; exact ha0, by rw [t1]; exact ha1⟩
    obtain ⟨j, k, hjk, hj, hk⟩ := two
    have hsub : ({j, k} : Finset (Fin 3)) ⊆
        Finset.univ.filter fun l => Cslib.CodingTheory.ReedSolomon.encode
          (points (overF4 1)) p l ≠ target (overF4 1) l := by
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hconst]
      rcases hl with rfl | rfl
      · exact hj
      · exact hk
    have h2 : 2 ≤ hammingDist (Cslib.CodingTheory.ReedSolomon.encode (points (overF4 1)) p)
        (target (overF4 1)) := by
      calc 2 = ({j, k} : Finset (Fin 3)).card := (Finset.card_pair hjk).symm
        _ ≤ _ := by
          unfold hammingDist
          convert Finset.card_le_card hsub
    have hd' : hammingDist (Cslib.CodingTheory.ReedSolomon.encode (points (overF4 1)) p)
        (target (overF4 1)) ≤ 1 := hd
    omega
  simp [maximumLikelihoodDecodingOfReedSolomonCodesDec, bitDecode_bitEncode, hw, hinf]

/-- Malformed: the point `0` listed twice. With bound `2` the zero codeword is within distance
`2` of any target, so the feasibility predicate alone accepts the instance. -/
example : MaximumLikelihoodDecodingOfReedSolomonCodesFeasible
      (overF2 [[false], [false]] [[true], [true]] 2) ∧
    ¬ WellFormed (overF2 [[false], [false]] [[true], [true]] 2) ∧
    maximumLikelihoodDecodingOfReedSolomonCodesDec
      (bitEncode (overF2 [[false], [false]] [[true], [true]] 2)) = false := by
  have hw : ¬ WellFormed (overF2 [[false], [false]] [[true], [true]] 2) :=
    fun h => absurd h.2.2.2.2.1 (by decide)
  refine ⟨⟨irreducible_overF2 _ _ _, 0, Submodule.zero_mem _,
    (hammingDist_le_card_fintype).trans (by simp)⟩, hw, ?_⟩
  simp [maximumLikelihoodDecodingOfReedSolomonCodesDec, bitDecode_bitEncode, hw]

/-- Malformed: the defining polynomial `1` (bits `1`) has degree `0`. -/
example : ¬ WellFormed (([true], [[]], 1, [[]], 1) :
    MaximumLikelihoodDecodingOfReedSolomonCodesInstance) := fun h => absurd h.1 (by decide)

/-- Malformed: the degree bound `k = 0`. -/
example : ¬ WellFormed (overF2 [[false]] [[true]] 1 |>.1, [[false]], 0, [[true]], 1) :=
  fun h => absurd h.2.2.2.2.2.2.2.1 (by decide)

/-- Convention: a missing target vector reads as `[]`, the field element `0` (`getD`). -/
example : target (overF2 [[false]] [] 1) 0 = 0 := by simp [target, toField]

/-- A lone continuation bit is a truncated instance encoding. -/
example : maximumLikelihoodDecodingOfReedSolomonCodesDec [true] = false := by
  have h : bitDecode (α := MaximumLikelihoodDecodingOfReedSolomonCodesInstance) [true] = none := rfl
  simp [maximumLikelihoodDecodingOfReedSolomonCodesDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodes
