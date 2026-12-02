/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.FullSibIBDHaldaneProcess

/-! # Tests for `Domains.Biology.StatisticalGenetics.FullSibIBDVariance`

The variance theorem applies to the Poisson crossover model of
`Domains.Biology.StatisticalGenetics.FullSibIBDHaldaneProcess`, so its hypotheses are satisfiable;
the IBD proportion takes the values `0`, `1 / 2` and `1`.
-/

namespace DomainsTest.Biology.StatisticalGenetics.FullSibIBDVariance

open MeasureTheory ProbabilityTheory MathlibExt.Biology.StatisticalGenetics.FullSibIBD

/-- The IBD proportion is `0`, `1 / 2` or `1`. -/
example {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {l : ι → ℝ}
    (M : FullSibHaldaneModel μ l) (k : ι) (x : ℝ) (ω : Ω) :
    M.ibdProportion k x ω ∈ ({0, 1 / 2, 1} : Set ℝ) := by
  unfold FullSibHaldaneModel.ibdProportion FullSibHaldaneModel.ibdPat FullSibHaldaneModel.ibdMat
  split_ifs <;> norm_num

/-- Non-vacuity: in the Poisson crossover model, the IBD proportion has variance `1 / 8` at a
locus. -/
example : Var[(haldaneSibModel (Fin 1) fun _ => 1).ibdProportion 0 (1 / 2);
    haldaneSibMeasure (Fin 1)] = 1 / 8 :=
  (((haldaneSibModel (Fin 1) fun _ => 1).variance_ibd_sharing fun _ => one_pos).1 0 (1 / 2)
    ⟨by norm_num, by norm_num⟩).2.1

/-- In the Poisson crossover model, the paternal IBD indicators at the two ends of an autosome
of `1` Morgan have covariance `exp (-4) / 4`. -/
example : cov[(haldaneSibModel (Fin 1) fun _ => 1).ibdPat 0 0,
    (haldaneSibModel (Fin 1) fun _ => 1).ibdPat 0 1; haldaneSibMeasure (Fin 1)] =
      1 / 4 * Real.exp (-4) := by
  have h := ((haldaneSibModel (Fin 1) fun _ => 1).variance_ibd_sharing fun _ => one_pos).2.1 0 0
    ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
  rw [h.1, h.2.2]
  norm_num

/-- Twenty-two autosomes of `35 / 22` Morgans each: the genome-wide variance in the Poisson
crossover model exceeds its first-order approximation by `22 * exp (-(4 * (35 / 22))) / 78400`.
-/
example : Var[(haldaneSibModel (Fin 22) fun _ => 35 / 22).genomeIBD; haldaneSibMeasure (Fin 22)] =
    1 / (16 * 35) - 22 / (64 * 35 ^ 2) + 22 * Real.exp (-(4 * (35 / 22))) / (64 * 35 ^ 2) := by
  rw [((haldaneSibModel (Fin 22) fun _ => (35 / 22 : ℝ)).variance_ibd_sharing
    fun _ => by norm_num).2.2.2.1.2.1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

end DomainsTest.Biology.StatisticalGenetics.FullSibIBDVariance
