/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.PolynomialResidueCode
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.NormNum

/-! # Three coprime quadratic moduli over the field of three elements -/

namespace PolynomialResidueCodeTest
open MathlibExt.Combinatorics.Coding.PolynomialResidueCode Polynomial Finset

private abbrev K := ZMod 3
private def point (i : Fin 3) : K := (i.val : K)
private noncomputable def E (i : Fin 3) : K[X] := (X - C (R := K) (point i))^2
private lemma deg (i : Fin 3) : (E i).natDegree = 2 := by simp [E, natDegree_pow]
private lemma cop : Pairwise fun i j ↦ IsCoprime (E i) (E j) := by
  intro i j hij
  have h : Function.Injective point := by decide
  exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (h.ne hij)).isUnit).pow

private lemma low : E 0 ∈ degreeLT K 3 := by
  apply mem_degreeLT.mpr
  have hne : E 0 ≠ 0 := by intro h; simpa [h] using deg 0
  rw [degree_eq_natDegree hne, deg]; decide

private noncomputable def u : Fin 3 → K := degreeLTEquiv K 3 ⟨E 0, low⟩
private lemma u_ne : u ≠ 0 := by
  intro h
  have hz : E 0 = 0 := (degreeLTEquiv_eq_zero_iff_eq_zero low).mp h
  simpa [hz] using deg 0

-- The message polynomial E₀ has zero remainder at check 0, attaining the agreement limit of one.
example : hammingDist (encode 2 E u) (encode 2 E (0 : Fin 3 → K)) = 2 := by
  apply le_antisymm _ (distance_bound E (by decide : 0 < 2) deg cop u_ne)
  have he : encode 2 E u 0 = encode 2 E (0 : Fin 3 → K) 0 := by
    funext j; simp [u, encode]
  unfold hammingDist
  calc _ ≤ (univ.erase (0 : Fin 3)).card := by
           apply card_le_card; intro i hi
           exact mem_erase.mpr ⟨fun h ↦ (mem_filter.mp hi).2 (h ▸ he), mem_univ _⟩
       _ = 2 := by decide

-- With three input coefficients the code has 27 words over the 9-symbol output alphabet.
example : (univ.image (encode 2 E (k := 3))).card = 27 ∧
    Real.logb 9 (univ.image (encode 2 E (k := 3))).card / 3 = 1/2 := by
  have h := (size_and_rate E (by decide : 0 < 2) deg cop (by decide : 3 ≤ 3*2)).2
  norm_num [ZMod.card, Fintype.card_fun] at h ⊢
  exact h

end PolynomialResidueCodeTest
