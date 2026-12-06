/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Phosphorylation-to-oxygen ratio

The P/O ratio divides the moles of external ADP phosphorylated to ATP by the moles
of oxygen *atoms* reduced to water. The ratio per oxygen molecule is twice as large.
When all the electrons from a single donor reach oxygen, conservation of electron
pairs relates the ratio per mole of that donor to P/O. The model uses observed
amounts and specifies neither a reaction procedure nor an empirical yield.

## Reference

I. N. Watt, M. G. Montgomery, M. J. Runswick, A. G. W. Leslie, and J. E. Walker,
*Bioenergetic cost of making an adenosine triphosphate molecule in animal mitochondria*,
Proceedings of the National Academy of Sciences 107 (2010), 16823–16827,
section “Bioenergetic Implications”. <https://doi.org/10.1073/pnas.1011099107>
-/

@[expose] public section

namespace Domains.Biology.Biochemistry.PhosphorylationOxygenRatio

/-- **P/O observation.** The molar amounts in one observation: the nonnegative amount of
external ADP phosphorylated to ATP and the positive amount of oxygen atoms reduced to water.
The denominator counts atoms, not oxygen molecules. A donor-specific interpretation requires
that the donor is the sole electron source in the observation. -/
structure Observation where
  /-- Moles of external ADP phosphorylated to ATP. -/
  phosphorylatedADP : ℝ
  /-- Moles of oxygen atoms reduced to water. -/
  oxygenAtoms : ℝ
  phosphorylatedADP_nonneg : 0 ≤ phosphorylatedADP
  oxygenAtoms_pos : 0 < oxygenAtoms

namespace Observation

/-- **P/O ratio.** Moles of external ADP phosphorylated per mole of oxygen atoms reduced.
The ratio is dimensionless and need not be an integer. -/
noncomputable def poRatio (o : Observation) : ℝ := o.phosphorylatedADP / o.oxygenAtoms

/-- **Nonnegativity of P/O.** Nonnegative phosphorylation gives a nonnegative ratio. -/
theorem poRatio_nonneg (o : Observation) : 0 ≤ o.poRatio :=
  div_nonneg o.phosphorylatedADP_nonneg o.oxygenAtoms_pos.le

/-- **Zero P/O.** With positive oxygen use, the ratio is zero exactly when no external
ADP was phosphorylated. -/
theorem poRatio_eq_zero_iff (o : Observation) : o.poRatio = 0 ↔ o.phosphorylatedADP = 0 := by
  rw [poRatio, div_eq_iff o.oxygenAtoms_pos.ne', zero_mul]

/-- **P/O per oxygen molecule.** Each oxygen molecule accounts for two oxygen atoms;
normalizing by molecules instead of atoms doubles the ratio. -/
theorem perOxygenMolecule_eq_two_mul_poRatio (o : Observation) {oxygenMolecules : ℝ}
    (hAtoms : o.oxygenAtoms = 2 * oxygenMolecules) :
    o.phosphorylatedADP / oxygenMolecules = 2 * o.poRatio := by
  rw [poRatio, hAtoms]
  calc
    _ = (2 * o.phosphorylatedADP) / (2 * oxygenMolecules) :=
      (mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)).symm
    _ = _ := mul_div_assoc _ _ _

/-- **P/O per electron pair.** Reducing each oxygen molecule to water takes four electrons.
Since each molecule contains two atoms, the amount of transferred electron pairs is the
amount of oxygen atoms. Thus normalizing by electron pairs gives the same P/O ratio. -/
theorem perElectronPair_eq_poRatio (o : Observation) {oxygenMolecules electrons : ℝ}
    (hAtoms : o.oxygenAtoms = 2 * oxygenMolecules) (hElectrons : electrons = 4 * oxygenMolecules) :
    o.phosphorylatedADP / (electrons / 2) = o.poRatio := by
  have hPairs : electrons / 2 = o.oxygenAtoms := by linarith
  rw [hPairs, poRatio]

/-- **P/O per donor.** Suppose one donor supplies all electrons transferred to oxygen,
with `pairsPerDonor > 0` pairs per molecule of donor. When there are two oxygen atoms
and four transferred electrons per oxygen molecule reduced, the yield per mole of donor
is `pairsPerDonor` times the yield per mole of oxygen atoms. -/
theorem perDonor_eq_mul_poRatio (o : Observation) {oxygenMolecules electrons donors : ℝ}
    {pairsPerDonor : ℝ} (hPairs : 0 < pairsPerDonor)
    (hAtoms : o.oxygenAtoms = 2 * oxygenMolecules) (hElectrons : electrons = 4 * oxygenMolecules)
    (hDonor : electrons = 2 * (pairsPerDonor * donors)) :
    o.phosphorylatedADP / donors = pairsPerDonor * o.poRatio := by
  have h : o.oxygenAtoms = pairsPerDonor * donors := by linarith
  rw [poRatio, h]
  calc
    _ = (pairsPerDonor * o.phosphorylatedADP) / (pairsPerDonor * donors) :=
      (mul_div_mul_left _ _ hPairs.ne').symm
    _ = _ := mul_div_assoc _ _ _

/-- **P/O for a one-pair donor.** Suppose there are two oxygen atoms and four transferred
electrons per oxygen molecule reduced to water. If each molecule of the sole donor supplies
one electron pair to oxygen, the yield per mole of oxidized donor is its P/O ratio. -/
theorem perOnePairDonor_eq_poRatio (o : Observation) {oxygenMolecules electrons donors : ℝ}
    (hAtoms : o.oxygenAtoms = 2 * oxygenMolecules) (hElectrons : electrons = 4 * oxygenMolecules)
    (hDonor : electrons = 2 * donors) : o.phosphorylatedADP / donors = o.poRatio := by
  simpa only [one_mul] using o.perDonor_eq_mul_poRatio (pairsPerDonor := 1)
    (by norm_num) hAtoms hElectrons (by simpa only [one_mul] using hDonor)

/-- **Common-unit invariance of P/O.** Expressing both amounts in a new common unit
multiplies them by the same positive factor and leaves the ratio unchanged. -/
theorem poRatio_eq_of_common_scale (o p : Observation) {s : ℝ} (hs : 0 < s)
    (hADP : p.phosphorylatedADP = s * o.phosphorylatedADP)
    (hAtoms : p.oxygenAtoms = s * o.oxygenAtoms) : p.poRatio = o.poRatio := by
  simp only [poRatio, hADP, hAtoms]
  exact mul_div_mul_left _ _ hs.ne'

end Observation
end Domains.Biology.Biochemistry.PhosphorylationOxygenRatio
