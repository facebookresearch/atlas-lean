/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.MoranHomingDrive
import Mathlib.Tactic.Ring

/-! Tests for the Moran model of a homing drive: the transmission probabilities at the two
extreme values of the homing parameter, the allele counts of a genotype, and the offspring
law of two homozygous parents. -/

namespace DomainsTest.Biology.PopulationGenetics.MoranHomingDrive

open Domains.Biology.PopulationGenetics.MoranHomingDrive

/-- Without homing the drive heterozygote transmits each of its alleles with probability
`1/2`, and never a resistant allele beyond that half. -/
theorem gamete_WD_zero :
    gamete 0 Genotype.WD Allele.D = 1 / 2 ∧ gamete 0 Genotype.WD Allele.R = 1 / 2 ∧
      gamete 0 Genotype.WD Allele.W = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [gamete,
      Allele.W, Allele.D, Allele.R, Genotype.WW, Genotype.WD, Genotype.WR,
      Genotype.DD, Genotype.DR, Genotype.RR, Matrix.cons_val_succ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]

/-- With perfect homing it transmits the drive allele always. -/
theorem gamete_WD_one :
    gamete 1 Genotype.WD Allele.D = 1 ∧ gamete 1 Genotype.WD Allele.R = 0 := by
  constructor <;> norm_num [gamete,
      Allele.W, Allele.D, Allele.R, Genotype.WW, Genotype.WD, Genotype.WR,
      Genotype.DD, Genotype.DR, Genotype.RR, Matrix.cons_val_succ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]

/-- The transmission probabilities of the drive heterozygote sum to `1` for every homing
parameter. -/
theorem sum_gamete_WD (P : ℝ) : ∑ A, gamete P Genotype.WD A = 1 :=
  sum_gamete Genotype.WD

/-- A drive homozygote carries two drive alleles and no others. -/
theorem count_DD :
    Genotype.DD.count Allele.D = 2 ∧ Genotype.DD.count Allele.W = 0 ∧
      Genotype.DD.count Allele.R = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [Genotype.count, Genotype.alleles,
      Allele.W, Allele.D, Allele.R, Genotype.WW, Genotype.WD, Genotype.WR,
      Genotype.DD, Genotype.DR, Genotype.RR, Matrix.cons_val_succ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]

/-- A drive/wild-type pair of homozygous parents produces a heterozygote with certainty. -/
theorem offspring_WW_DD (P : ℝ) :
    offspring P Genotype.WW Genotype.DD Genotype.WD = 1 ∧
      offspring P Genotype.WW Genotype.DD Genotype.WW = 0 ∧
      offspring P Genotype.WW Genotype.DD Genotype.DD = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [offspring, gamete, Genotype.alleles, Genotype.IsHomozygote,
      Allele.W, Allele.D, Allele.R, Genotype.WW, Genotype.WD, Genotype.WR,
      Genotype.DD, Genotype.DR, Genotype.RR, Matrix.cons_val_succ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]

/-- The offspring probabilities of that pair sum to `1`, as they do for every pair. -/
theorem sum_offspring_WW_DD (P : ℝ) : ∑ γ, offspring P Genotype.WW Genotype.DD γ = 1 :=
  sum_offspring Genotype.WW Genotype.DD

/-- Two drive heterozygotes produce a drive homozygote with probability `((1+P)/2)²`. -/
theorem offspring_WD_WD (P : ℝ) :
    offspring P Genotype.WD Genotype.WD Genotype.DD = ((1 + P) / 2) ^ 2 := by
  norm_num [offspring, gamete, Genotype.alleles, Genotype.IsHomozygote,
      Allele.W, Allele.D, Allele.R, Genotype.WW, Genotype.WD, Genotype.WR,
      Genotype.DD, Genotype.DR, Genotype.RR, Matrix.cons_val_succ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]
  ring

end DomainsTest.Biology.PopulationGenetics.MoranHomingDrive
