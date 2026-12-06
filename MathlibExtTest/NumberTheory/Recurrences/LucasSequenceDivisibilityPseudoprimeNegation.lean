/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasFrobeniusPseudoprimeOfIsEulerLucasPseudoprime
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime

/-! # Sign invariance of the Lucas pseudoprime tests -/

namespace MathlibExtTest.LucasPseudoprimeNegation

open MetaMathlibExt

private abbrev posParams : LucasSequenceParams := ⟨6, -7, by decide⟩
private abbrev negParams : LucasSequenceParams := ⟨-6, -7, by decide⟩

-- D = 64 and J(64 | 25) = 1. Compute the four residues independently for each sign of P,
-- and check compositeness and both Frobenius coprimality conditions.
example :
    jacobiSym 64 25 = 1 ∧ ((25 : ℤ) - jacobiSym 64 25).toNat = 24 ∧ ¬ Nat.Prime 25 ∧
    Int.gcd 25 (6 * (-7) * 64) = 1 ∧ Int.gcd 25 (-6 * (-7) * 64) = 1 ∧
    (lucasU posParams 24 % 25, lucasU posParams 25 % 25,
      lucasV posParams 25 % 25, lucasV posParams 24 % 25) = (0, 1, 6, 2) ∧
    (lucasU negParams 24 % 25, lucasU negParams 25 % 25,
      lucasV negParams 25 % 25, lucasV negParams 24 % 25) = (0, 1, 19, 2) := by
  have hpos := (lucas_binet_formulas_of_field posParams (7 : ℚ) (-1)
    (by norm_num [posParams]) (by norm_num [posParams])).1 (by decide)
  have hneg := (lucas_binet_formulas_of_field negParams (1 : ℚ) (-7)
    (by norm_num [negParams]) (by norm_num [negParams])).1 (by decide)
  have u24 : lucasU posParams 24 = 23947653922570801800 := by
    have h := (hpos 24).1
    norm_num at h
    exact_mod_cast h
  have u25 : lucasU posParams 25 = 167633577457995612601 := by
    have h := (hpos 25).1
    norm_num at h
    exact_mod_cast h
  have v24 : lucasV posParams 24 = 191581231380566414402 := by
    have h := (hpos 24).2
    norm_num at h
    exact_mod_cast h
  have v25 : lucasV posParams 25 = 1341068619663964900806 := by
    have h := (hpos 25).2
    norm_num at h
    exact_mod_cast h
  have u24' : lucasU negParams 24 = -23947653922570801800 := by
    have h := (hneg 24).1
    norm_num at h
    exact_mod_cast h
  have u25' : lucasU negParams 25 = 167633577457995612601 := by
    have h := (hneg 25).1
    norm_num at h
    exact_mod_cast h
  have v24' : lucasV negParams 24 = 191581231380566414402 := by
    have h := (hneg 24).2
    norm_num at h
    exact_mod_cast h
  have v25' : lucasV negParams 25 = -1341068619663964900806 := by
    have h := (hneg 25).2
    norm_num at h
    exact_mod_cast h
  rw [u24, u25, v24, v25, u24', u25', v24', v25']
  have hJ : jacobiSym 64 25 = 1 := by norm_num
  rw [hJ]
  decide

-- Client: transfer a Frobenius certificate for the same modulus and parameters.
example (hL : IsNondegenerateLucasPair posParams.p posParams.q)
    (h : IsLucasFrobeniusPseudoprime negParams 25) : IsLucasFrobeniusPseudoprime posParams 25 :=
  (pseudoprime_iff_neg_p posParams hL 25 ⟨12, rfl⟩ (by decide) (by decide)).2.2.2.2.mpr h

end MathlibExtTest.LucasPseudoprimeNegation
