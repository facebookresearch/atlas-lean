/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Bioinformatics.IsotopePeakFolding
import Mathlib.Tactic.NormNum

/-!
# Examples of isotope peak folding

The carbon-like and hydrogen-like binary laws use illustrative, not measured, abundances
and masses. In the mixed `+1` peak the two exact masses differ and occur in a `1 : 3` ratio.
Source for the folding model: Böcker et al., *SIRIUS*, §3.3.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.Bioinformatics.IsotopePeakFolding

open Domains.Biology.Bioinformatics.IsotopePeakFolding
open Finset

noncomputable section

private def carbon := binaryAtom 12 (3 / 4) 12 (13 + 1 / 300) (by norm_num) (by norm_num)
private def hydrogen := binaryAtom 1 (1 / 2) 1 (2 + 1 / 100) (by norm_num) (by norm_num)

example : (carbon.join carbon).nominal (0, 1) = 25 := rfl

example : (carbon.pattern.fold carbon.pattern).prob.coeff 1 = 3 / 8 ∧
    (carbon.pattern.fold carbon.pattern).mean 1 = 25 + 1 / 300 := by
  rw [← Molecule.pattern_join]
  obtain ⟨hp, hm⟩ := (carbon.join carbon).peak_eq 1
  rw [hp, hm]
  norm_num [Molecule.nominal, Molecule.join, carbon, binaryAtom, sum_filter,
    Fintype.sum_prod_type, Fin.sum_univ_two]

example : (carbon.pattern.fold hydrogen.pattern).prob.coeff 1 = 1 / 2 ∧
    (carbon.pattern.fold hydrogen.pattern).mean 1 = 14 + 1 / 120 := by
  rw [← Molecule.pattern_join]
  obtain ⟨hp, hm⟩ := (carbon.join hydrogen).peak_eq 1
  rw [hp, hm]
  norm_num [Molecule.nominal, Molecule.join, carbon, hydrogen, binaryAtom, sum_filter,
    Fintype.sum_prod_type, Fin.sum_univ_two]

example : (carbon.pattern.fold hydrogen.pattern).prob.coeff 3 = 0 ∧
    (carbon.pattern.fold hydrogen.pattern).mean 3 = 0 := by
  rw [← Molecule.pattern_join]
  obtain ⟨hp, hm⟩ := (carbon.join hydrogen).peak_eq 3
  rw [hp, hm]
  norm_num [Molecule.nominal, Molecule.join, carbon, hydrogen, binaryAtom, sum_filter,
    Fintype.sum_prod_type, Fin.sum_univ_two]

example : ratioPrefix 3 (3 / 4) 4 = (0, [1 / 64, 9 / 64, 27 / 64, 27 / 64]) := by
  norm_num [ratioPrefix]

example : (entry (squareAndMultiply foldPrefix (Pattern.unit.prefix 2)
    (carbon.pattern.prefix 2) 5).1 1).1 = 405 / 1024 := by
  rw [squareAndMultiply_correct]
  simp [entry, Pattern.prefix, carbon, binary_copies_prob]
  norm_num [Nat.choose]

example : (entry (foldPrefix (carbon.pattern.prefix 1) (carbon.pattern.prefix 1)) 0).1 =
    9 / 16 := by
  rw [foldPrefix_correct]
  simp only [entry, Nat.zero_lt_one, dite_true, Pattern.prefix, Vector.getElem_ofFn]
  rw [(carbon.pattern.folding_recurrence carbon.pattern 0).1]
  norm_num [carbon, binaryAtom, Molecule.pattern, Chemistry.Spectrometry.coeff_atomPattern,
    sum_filter, Fin.sum_univ_two]

end

end DomainsTest.Biology.Bioinformatics.IsotopePeakFolding
