/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.DescartesNonrealization
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathlibExt.Algebra.DescartesNonrealization

open Polynomial

-- The same pattern is indexed by ascending exponent in the API and printed in reverse.
example : List.ofFn degreeNinePattern =
    [false, true, true, true, true, false, false, false, false, true] := by
  decide +kernel

example : (List.ofFn degreeNinePattern).reverse =
    [true, false, false, false, false, true, true, true, true, false] := by
  decide +kernel

example : IsAdmissible degreeNinePattern 1 6 := degreeNinePattern_admissible

-- Test the parity conditions independently of the numerical upper bounds.
example : ¬ IsAdmissible degreeNinePattern 2 6 := by
  have h : signChanges degreeNinePattern = 3 := congrArg Prod.fst degreeNinePattern_descartesPair
  simp [IsAdmissible, h]

example : ¬ IsAdmissible degreeNinePattern 1 5 := by
  have h : signChanges degreeNinePattern = 3 := congrArg Prod.fst degreeNinePattern_descartesPair
  simp [IsAdmissible, h]

-- Compute both Descartes entries on the coefficient signs and on the signs after x ↦ -x.
private def representativeCoeff (k : Fin 10) : ℤ := if degreeNinePattern k then 1 else -1

example : (List.ofFn representativeCoeff).signVariations = 3 := by
  decide +kernel

example : (List.ofFn fun k : Fin 10 => (-1 : ℤ) ^ k.val * representativeCoeff k).signVariations =
    6 := by
  decide +kernel

-- A concrete realizable mixed pair keeps the realization definition from becoming vacuous.
example : IsRealizable (d := 2) (fun k => decide (0 < k.val)) 1 1 := by
  classical
  let q : Polynomial ℝ := (X - C 1) * (X - C (-3))
  have hm := (monic_X_sub_C (1 : ℝ)).mul (monic_X_sub_C (-3 : ℝ))
  have hdeg : q.natDegree = 2 := by
    change ((X - C (1 : ℝ)) * (X - C (-3))).natDegree = 2
    rw [(monic_X_sub_C (1 : ℝ)).natDegree_mul (monic_X_sub_C (-3 : ℝ))]
    simp only [natDegree_X_sub_C]
  have hq : q = X ^ 2 + C 2 * X - C 3 := by
    simp only [q, map_neg]
    norm_num [map_ofNat]
    ring
  have hr : q.roots = ({1, -3} : Multiset ℝ) := by
    rw [show q = _ from rfl, roots_mul hm.ne_zero, roots_X_sub_C, roots_X_sub_C]
    rfl
  refine ⟨q, hdeg, ?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num [hq, coeff_X_pow, coeff_C_mul_X]
  · norm_num [hr]
  · norm_num [hr, Multiset.filter_cons, Multiset.filter_singleton]
  · norm_num [hr, Multiset.filter_cons, Multiset.filter_singleton]

example : ¬ IsRealizable degreeNinePattern 1 6 := degreeNinePattern_nonrealizable

example : ¬ mixedAdmissiblePairsRealizable := mixedAdmissiblePairsRealizable_refuted

end MathlibExt.Algebra.DescartesNonrealization
