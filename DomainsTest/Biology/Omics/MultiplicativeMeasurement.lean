/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.MultiplicativeMeasurement
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for multiplicative measurement -/

namespace DomainsTest.Biology.Omics.MultiplicativeMeasurement

open MathlibExt.Biology.Omics.Normalization MathlibExt.Biology.Omics.CompositionalCoherence
open Domains.Biology.Omics.MultiplicativeMeasurement

private def pair (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : PosComposition (Fin 2) :=
  ⟨![x, y], fun i => by fin_cases i <;> assumption⟩

private def efficiency : PosComposition (Fin 2) := pair 1 3 (by norm_num) (by norm_num)

private def evenSample : PosComposition (Fin 2) := pair 2 2 (by norm_num) (by norm_num)

private def skewSample : PosComposition (Fin 2) := pair 3 1 (by norm_num) (by norm_num)

-- The observations sum to one for any inputs, even when neither input is normalized.
example {ι : Type*} [Fintype ι] [Nonempty ι] (a b : PosComposition ι) :
    ∑ i, (expectedComposition a b).1 i = 1 := sum_closureOp _

-- A one-part sample has observed fraction one for every positive efficiency.
example (a b : PosComposition (Fin 1)) : (expectedComposition a b).1 0 = 1 := by
  rw [expectedComposition_apply, Fin.sum_univ_one, div_self (mul_pos (a.2 0) (b.2 0)).ne']

-- Multiplying the abundances (2,2) by (1,3) and closing gives (1/4,3/4).
example : (expectedComposition evenSample efficiency).1 = ![1 / 4, 3 / 4] := by
  funext i
  fin_cases i <;>
    norm_num [expectedComposition_apply, evenSample, efficiency, pair, Fin.sum_univ_two]

-- All positive rescalings of (1,3) keep even the individual observed fractions fixed.
example (c : ℝ) (hc : 0 < c) :
    (expectedComposition evenSample (efficiency.smul c hc)).1 1 = 3 / 4 := by
  rw [expectedComposition_smul_efficiency, expectedComposition_apply]
  norm_num [evenSample, efficiency, pair, Fin.sum_univ_two]

/-- With fixed efficiencies, the fold error of one fixed part can be `1/2` in one sample and
`2/3` in another. -/
public theorem exists_sample_dependent_fold_error :
    ∃ (b a a' : PosComposition (Fin 2)) (i : Fin 2),
      (expectedComposition a b).1 i / (closureOp a).1 i = 1 / 2 ∧
      (expectedComposition a' b).1 i / (closureOp a').1 i = 2 / 3 := by
  refine ⟨efficiency, evenSample, skewSample, 0, ?_, ?_⟩
  · norm_num [expectedComposition_apply, closureOp, evenSample, efficiency, pair, Fin.sum_univ_two]
  · rw [expectedComposition_div_underlying]
    norm_num [closureOp, skewSample, efficiency, pair, Fin.sum_univ_two]

end DomainsTest.Biology.Omics.MultiplicativeMeasurement
