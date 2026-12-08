/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Domains.Biology.StatisticalGenetics.LanderGreenLikelihoodEqForward

/-!
# Expected maternal-plasma allelic fraction

The expected homolog-I fraction of maternal plasma at a heterozygous, phased maternal locus, for a
fetus with a given vector of maternally inherited copies and one paternally inherited copy
(`maternalPlasmaAllelicFraction`).

Source: G. Genovese et al., "Chromosomal phase improves aneuploidy detection in non-invasive
prenatal testing at low fetal DNA fractions", Scientific Reports 12 (2022), 12025,
Methods "NIPT simulation", https://doi.org/10.1038/s41598-022-14049-5.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.MaternalPlasmaAllelicFraction

open MathlibExt.Biology.PopulationGenetics.HardyWeinberg (transmit)
open WantedExt.Biology.StatisticalGenetics.LanderGreenWanted (InheritanceVector)

/-- **Expected plasma homolog-I fraction.**
Expected homolog-I fraction at a heterozygous, phased maternal locus. The mother has one copy of
each homolog; `true` and `false` label homologs I and II. The vector `v` lists the `n` maternally
inherited fetal copies, and the fetus also has one paternally inherited copy. The paternal match has
law $\mathrm{transmit}(\mathtt{true}, \mathtt{false})$, encoding equal probabilities of matching
either maternal allele. Each maternal copy has weight $1 - f$ and each fetal copy weight $f$. This
weighted-copy ratio represents the plasma allelic fraction for $0 \le f < 1$. -/
noncomputable def maternalPlasmaAllelicFraction (f : ℝ) {n : ℕ}
    (v : InheritanceVector n) : ℝ :=
  ((1 - f) + f * ((∑ i : Fin n, if v i then (1 : ℝ) else 0) +
    (transmit (true, false) true).toReal)) / (2 * (1 - f) + ((n : ℝ) + 1) * f)

end Domains.Biology.StatisticalGenetics.MaternalPlasmaAllelicFraction
