/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.PhosphorylationOxygenRatio
import Mathlib.Tactic.NormNum

open Domains.Biology.Biochemistry.PhosphorylationOxygenRatio

private def sample : Observation := ⟨5, 4, by norm_num, by norm_num⟩

-- Five moles of ATP per four moles of oxygen atoms need not give an integer ratio.
example : sample.poRatio = 5 / 4 := by norm_num [Observation.poRatio, sample]

-- The same observation uses two moles of oxygen molecules, not four.
example : sample.phosphorylatedADP / 2 = (5 : ℝ) / 2 ∧
    sample.phosphorylatedADP / 2 = 2 * sample.poRatio := by
  exact ⟨rfl, sample.perOxygenMolecule_eq_two_mul_poRatio (by norm_num [sample])⟩

-- Eight moles of electrons are four moles of electron pairs, giving the atom-based ratio.
example : sample.phosphorylatedADP / (8 / 2) = sample.poRatio :=
  sample.perElectronPair_eq_poRatio (oxygenMolecules := 2) (by norm_num [sample]) (by norm_num)

-- Four moles of a one-pair donor and two moles of a two-pair donor give the same
-- electron total. Their denominators, and hence the yields per mole of donor, differ.
example : sample.phosphorylatedADP / 4 = sample.poRatio :=
  sample.perOnePairDonor_eq_poRatio (oxygenMolecules := 2) (electrons := 8)
    (by norm_num [sample]) (by norm_num) (by norm_num)

example : sample.phosphorylatedADP / 2 = 2 * sample.poRatio :=
  sample.perDonor_eq_mul_poRatio (oxygenMolecules := 2) (electrons := 8)
    (by norm_num) (by norm_num [sample]) (by norm_num) (by norm_num)

private def noATP : Observation := ⟨0, 4, by norm_num, by norm_num⟩

example : noATP.poRatio = 0 := noATP.poRatio_eq_zero_iff.2 rfl

private def millimoles : Observation := ⟨5000, 4000, by norm_num, by norm_num⟩

example : millimoles.poRatio = sample.poRatio :=
  sample.poRatio_eq_of_common_scale millimoles (s := 1000)
    (by norm_num) (by norm_num [millimoles, sample]) (by norm_num [millimoles, sample])
