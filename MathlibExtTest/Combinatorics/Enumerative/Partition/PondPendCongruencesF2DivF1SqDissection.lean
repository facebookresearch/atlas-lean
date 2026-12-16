/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF2DivF1SqDissection
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the three-dissection of the reciprocal square-theta Euler quotient

After restoring the unit denominator `qEulerProduct 1 ^ 2`, coefficient extraction gives
three corollaries, one for each residue class modulo three, in positive degrees.

James A. Sellers, *Elementary Proofs of Congruences for POND and PEND
Partitions*, Journal of Integer Sequences 27 (2024), Article 24.4.7 (arXiv:2308.09999).
-/

open PowerSeries MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.PondPendCongruencesF2DivF1SqDissection

local notation "𝔣" => qEulerProduct

private noncomputable abbrev normalized :=
  𝔣 2 * invOfUnit (𝔣 1 ^ 2) 1 * 𝔣 3 ^ 8 * 𝔣 18 ^ 3

private lemma normalized_eq :
    normalized =
      expand 3 (by decide) (𝔣 2 ^ 4 * 𝔣 3 ^ 6) +
      X ^ 1 * expand 3 (by decide) (2 * 𝔣 1 * 𝔣 2 ^ 3 * 𝔣 3 ^ 3 * 𝔣 6 ^ 3) +
      X ^ 2 * expand 3 (by decide) (4 * 𝔣 1 ^ 2 * 𝔣 2 ^ 2 * 𝔣 6 ^ 6) := by
  have hu : IsUnit (𝔣 1 ^ 2) := by
    apply isUnit_iff_constantCoeff.mpr
    simp [constantCoeff_qEulerProduct (k := 1) (by decide)]
  have hc : invOfUnit (𝔣 1 ^ 2) 1 * 𝔣 1 ^ 2 = 1 := by
    apply invOfUnit_mul
    simp [constantCoeff_qEulerProduct (k := 1) (by decide)]
  simp only [map_mul, map_pow, map_ofNat, expand_qEulerProduct 3 1 (by decide)
    (by decide), expand_qEulerProduct 3 2 (by decide) (by decide),
    expand_qEulerProduct 3 3 (by decide) (by decide),
    expand_qEulerProduct 3 6 (by decide) (by decide)]
  norm_num only
  apply hu.mul_left_inj.mp
  dsimp only [normalized]
  linear_combination f2_div_f1_sq_dissection +
    𝔣 2 * 𝔣 3 ^ 8 * 𝔣 18 ^ 3 * hc

example (n : ℕ) : coeff (3 * (n + 1)) normalized = coeff (n + 1) (𝔣 2 ^ 4 * 𝔣 3 ^ 6) := by
  rw [normalized_eq]
  simp only [map_add, coeff_X_pow_mul', coeff_expand]
  split_ifs <;> simp_all <;> omega

example (n : ℕ) :
    coeff (3 * (n + 1) + 1) normalized =
      coeff (n + 1) (2 * 𝔣 1 * 𝔣 2 ^ 3 * 𝔣 3 ^ 3 * 𝔣 6 ^ 3) := by
  rw [normalized_eq]
  simp only [map_add, coeff_X_pow_mul', coeff_expand]
  split_ifs <;> simp_all <;> omega

example (n : ℕ) :
    coeff (3 * (n + 1) + 2) normalized =
      coeff (n + 1) (4 * 𝔣 1 ^ 2 * 𝔣 2 ^ 2 * 𝔣 6 ^ 6) := by
  rw [normalized_eq]
  simp only [map_add, coeff_X_pow_mul', coeff_expand]
  split_ifs <;> simp_all <;> omega

end MathlibExtTest.Combinatorics.Enumerative.Partition.PondPendCongruencesF2DivF1SqDissection
