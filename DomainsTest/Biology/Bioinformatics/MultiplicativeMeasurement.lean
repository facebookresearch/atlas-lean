/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Bioinformatics.MultiplicativeMeasurement
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Two-taxon communities measured with the same protocol -/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.Bioinformatics.MultiplicativeMeasurement

open MathlibExt.Biology.Omics.Normalization MathlibExt.Biology.Omics.CompositionalCoherence
open Domains.Biology.Omics.MultiplicativeMeasurement
open Domains.Biology.Bioinformatics.MultiplicativeMeasurement

private def profile (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : PosComposition (Fin 2) :=
  ⟨![x, y], fun i => by fin_cases i <;> assumption⟩

private def protocol := profile 1 4 (by norm_num) (by norm_num)
private def firstSample := profile 3 1 (by norm_num) (by norm_num)
private def secondSample := profile 1 3 (by norm_num) (by norm_num)

-- The underlying composition is (3/4, 1/4); closing (3, 4) instead gives the observation.
example : (closureOp firstSample).1 = ![3 / 4, 1 / 4] ∧
    (expectedComposition firstSample protocol).1 = ![3 / 7, 4 / 7] := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [expectedComposition_apply, closureOp, firstSample, protocol, profile,
      Fin.sum_univ_two]

-- Doubling every efficiency leaves the entire observed community unchanged.
example : (expectedComposition firstSample (protocol.smul 2 (by norm_num))).1 =
    ![3 / 7, 4 / 7] := by
  rw [expectedComposition_smul_efficiency]
  funext i
  fin_cases i <;> norm_num [expectedComposition_apply, firstSample, protocol, profile,
    Fin.sum_univ_two]

-- Changing abundances, not the protocol, changes the denominator and the second taxon's error.
example : meanEfficiency firstSample protocol = 7 / 4 ∧
    meanEfficiency secondSample protocol = 13 / 4 ∧
    (expectedComposition firstSample protocol).1 1 / (closureOp firstSample).1 1 = 16 / 7 ∧
    (expectedComposition secondSample protocol).1 1 / (closureOp secondSample).1 1 = 16 / 13 := by
  norm_num [meanEfficiency, expectedComposition_apply, closureOp, firstSample,
    secondSample, protocol, profile, Fin.sum_univ_two]

example : (expectedComposition firstSample protocol).1 0 / (closureOp firstSample).1 0 ≠
    (expectedComposition secondSample protocol).1 0 / (closureOp secondSample).1 0 := by
  rw [ne_eq, proportionError_eq_iff_meanEfficiency_eq]
  norm_num [meanEfficiency, closureOp, firstSample, secondSample, protocol, profile,
    Fin.sum_univ_two]

-- A constant protocol cannot give sample-dependent denominators, even for distinct taxa.
example : ¬ ∃ a a' : PosComposition (Fin 2),
    meanEfficiency a ⟨fun _ => 4, fun _ => by norm_num⟩ ≠
      meanEfficiency a' ⟨fun _ => 4, fun _ => by norm_num⟩ := by
  rw [exists_meanEfficiency_ne_iff]
  simp

example : ∃ a a' : PosComposition (Fin 2), meanEfficiency a protocol ≠ meanEfficiency a' protocol :=
  (exists_meanEfficiency_ne_iff protocol).2 ⟨0, 1, by norm_num [protocol, profile]⟩

end DomainsTest.Biology.Bioinformatics.MultiplicativeMeasurement
