/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.SpikeAndSlabELBO

/-!
# Tests for the spike-and-slab variational ELBO

A two-coordinate Gaussian regression with interior spike weights, positive variances,
nonzero design entries, shifted slab means, and unequal prior and variational slab variances.
The examples check admissibility, finite KL, both coordinate formulas, and the ELBO identity.

Source: H. Loya, G. Kalantzis, F. Cooper and P. F. Palamara,
"A scalable variational inference approach for increased mixed-model association power",
Nature Genetics (2025), Methods, equations (1)–(4),
https://doi.org/10.1038/s41588-024-02044-7.
-/

public section

namespace DomainsTest.Biology.SpikeAndSlabELBO

open MeasureTheory InformationTheory
open MathlibExt.Biology.StatisticalGenetics.BOLTLMMVariational
open WantedExt.Biology.SpikeAndSlabELBOWanted
open scoped ENNReal

private def design : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, -1]
private def phenotype : Fin 2 → ℝ := ![4, -1]
private noncomputable def weights : Fin 2 → ℝ := ![1 / 3, 2 / 3]
private def means : Fin 2 → ℝ := ![1, -2]
private def scales : Fin 2 → ℝ := ![2, 3]
private noncomputable def prior : Measure ℝ :=
  mixturePrior (Real.toNNReal (1 - (1 / 4 : ℝ))) (Real.toNNReal 6) 0
private noncomputable def factors (j : Fin 2) : Measure ℝ :=
  spikeAndSlabFactor (weights j) (means j) (scales j)

private lemma regression :
    (∀ j, IsAdmissible prior (factors j) ∧ klDiv (factors j) prior ≠ ∞ ∧
      (klDiv (factors j) prior).toReal =
        spikeAndSlabKL (1 / 4) 6 (weights j) (means j) (scales j)) ∧
    elbo design phenotype 7 prior factors =
      -(∫ β : Fin 2 → ℝ, ∑ i, (phenotype i - ∑ j, design i j * β j) ^ 2
        ∂(Measure.pi factors)) / (2 * 7) -
      (2 : ℝ) / 2 * Real.log (2 * Real.pi * 7) -
      ∑ j, spikeAndSlabKL (1 / 4) 6 (weights j) (means j) (scales j) := by
  exact kl_elbo_eq 2 2 design phenotype (1 / 4) 6 7 weights means scales
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j; fin_cases j <;> norm_num [weights])
    (by intro j; fin_cases j <;> norm_num [weights])
    (by intro j; fin_cases j <;> norm_num [scales])

example : ∀ j, IsAdmissible prior (factors j) ∧ klDiv (factors j) prior ≠ ∞ :=
  fun j => ⟨(regression.1 j).1, (regression.1 j).2.1⟩

example : (klDiv (factors 0) prior).toReal =
    (1 / 3 : ℝ) * Real.log (4 / 3) + (2 / 3 : ℝ) * Real.log (8 / 9) +
      (1 / 3 : ℝ) * (-(1 / 6) - Real.log (2 / 3)) := by
  convert (regression.1 0).2.2 using 1
  norm_num [spikeAndSlabKL, weights, means, scales]

example : (klDiv (factors 1) prior).toReal =
    (2 / 3 : ℝ) * Real.log (8 / 3) + (1 / 3 : ℝ) * Real.log (4 / 9) +
      (1 / 6 : ℝ) * (7 / 6 - Real.log (3 / 2)) := by
  convert (regression.1 1).2.2 using 1
  norm_num [spikeAndSlabKL, weights, means, scales]

example : elbo design phenotype 7 prior factors =
    -(∫ β : Fin 2 → ℝ, ∑ i, (phenotype i - ∑ j, design i j * β j) ^ 2
      ∂(Measure.pi factors)) / 14 - Real.log (14 * Real.pi) -
      (spikeAndSlabKL (1 / 4) 6 (1 / 3) 1 2 +
        spikeAndSlabKL (1 / 4) 6 (2 / 3) (-2) 3) := by
  have hlog : 2 * Real.pi * 7 = 14 * Real.pi := by ring
  have hden : (2 : ℝ) * 7 = 14 := by norm_num
  simpa [hlog, hden, weights, means, scales, Fin.sum_univ_two] using regression.2

end DomainsTest.Biology.SpikeAndSlabELBO
