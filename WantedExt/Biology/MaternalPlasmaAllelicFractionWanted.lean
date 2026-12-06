/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Domains.Biology.StatisticalGenetics.LanderGreenLikelihoodEqForward

@[expose] public section

namespace WantedExt.Biology.MaternalPlasmaAllelicFractionWanted

open MathlibExt.Biology.PopulationGenetics.HardyWeinberg (transmit)
open WantedExt.Biology.StatisticalGenetics.LanderGreenWanted (InheritanceVector)

/-- Expected homolog-I fraction at a heterozygous, phased maternal locus. The mother has one
copy of each homolog; `true` and `false` label homologs I and II. The vector `v` lists the
`n` maternally inherited fetal copies, and the fetus also has one paternally inherited copy.
The paternal match has law `transmit (true, false)`, encoding equal probabilities of matching
either maternal allele. Each maternal copy has weight `1 - f` and each fetal copy weight `f`.
This weighted-copy ratio represents the plasma allelic fraction for `0 ≤ f < 1`. -/
noncomputable def maternalPlasmaAllelicFraction (f : ℝ) {n : ℕ}
    (v : InheritanceVector n) : ℝ :=
  ((1 - f) + f * ((∑ i : Fin n, if v i then (1 : ℝ) else 0) +
    (transmit (true, false) true).toReal)) / (2 * (1 - f) + ((n : ℝ) + 1) * f)

/-- **Expected maternal-plasma allelic fraction under fetal inheritance states.** At a
heterozygous maternal locus phased to homologs I and II, let `0 ≤ f < 1`, with maternal and
fetal allele-copy weights `1 - f` and `f`, and equal expected paternal matches to the two
maternal alleles, as encoded by `maternalPlasmaAllelicFraction`.

The euploid states `H1` and `H2` inherit homolog I and homolog II respectively. A fetus
trisomic through a maternal meiotic error inherits two maternal copies: `H11` and `H22`
are single-parental-homolog (SPH) states and `H12` is a both-parental-homolog (BPH) state.
The expected homolog-I fractions are `1/2 + f/(2+f)`, `1/2 + f/4`, `1/2`, `1/2 - f/4`,
and `1/2 - f/(2+f)` for `H11`, `H1`, `H12`, `H2`, and `H22`, respectively, with the
weighted-copy ratios for the first three states also recorded explicitly.

Source: G. Genovese et al., "Chromosomal phase improves aneuploidy detection in non-invasive
prenatal testing at low fetal DNA fractions", Scientific Reports 12 (2022), 12025,
Methods "NIPT simulation", https://doi.org/10.1038/s41598-022-14049-5. -/
public theorem_wanted maternalPlasmaAllelicFraction_spec (f : ℝ)
    (hf : 0 ≤ f) (hf_lt : f < 1) :
    let H11 : InheritanceVector 2 := fun _ => true
    let H1 : InheritanceVector 1 := fun _ => true
    let H12 : InheritanceVector 2 := fun i => decide (i = 0)
    let H2 : InheritanceVector 1 := fun _ => false
    let H22 : InheritanceVector 2 := fun _ => false
    (maternalPlasmaAllelicFraction f H11 =
        ((5 / 2) * f + (1 - f)) / (3 * f + 2 * (1 - f)) ∧
      maternalPlasmaAllelicFraction f H11 = 1 / 2 + f / (2 + f)) ∧
    (maternalPlasmaAllelicFraction f H1 =
        ((3 / 2) * f + (1 - f)) / (2 * f + 2 * (1 - f)) ∧
      maternalPlasmaAllelicFraction f H1 = 1 / 2 + f / 4) ∧
    (maternalPlasmaAllelicFraction f H12 =
        ((3 / 2) * f + (1 - f)) / (3 * f + 2 * (1 - f)) ∧
      maternalPlasmaAllelicFraction f H12 = 1 / 2) ∧
    maternalPlasmaAllelicFraction f H2 = 1 / 2 - f / 4 ∧
    maternalPlasmaAllelicFraction f H22 = 1 / 2 - f / (2 + f)

end WantedExt.Biology.MaternalPlasmaAllelicFractionWanted
