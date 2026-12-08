/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.MultiContextExpression
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tests for the between- and within-individual decomposition

Instantiates `between_within_decomposition` on a concrete non-degenerate two-individual by
three-context array: both the context means and the residuals are nonzero. Checks the centering
and scaling hypotheses, the computed shared and specific values, the sum-of-squares split
`6 = 2 / 3 + 16 / 3`, and the mean-effect value, a shared-effect value and the shift identities
of the `geneticExpression` model on a one-point sample space.
-/

namespace DomainsTest.Biology.MultiContextExpression

open MeasureTheory ProbabilityTheory WantedExt.Biology.MultiContextExpressionWanted

/-- A centered, scaled two-individual by three-context expression array with nonzero context
means (`1 / 3`, `-1 / 3`) and nonzero residuals. -/
def Etest : Fin 2 × Fin 3 → ℝ :=
  fun p => ![![(1 : ℝ), 1, -1], ![(-1 : ℝ), -1, 1]] p.1 p.2

theorem Etest_center : ∀ c, (∑ i, Etest (i, c)) / (Fintype.card (Fin 2) : ℝ) = 0 := by
  intro c
  fin_cases c <;> norm_num [Etest, Fin.sum_univ_two, Fintype.card_fin]

theorem Etest_scale : ∀ c, (∑ i, Etest (i, c) ^ 2) / (Fintype.card (Fin 2) : ℝ) = 1 := by
  intro c
  fin_cases c <;> norm_num [Etest, Fin.sum_univ_two, Fintype.card_fin]

/-- The decomposition instantiated on `Etest` (all types live in `Type 0`). -/
abbrev Tmain :=
  between_within_decomposition.{0, 0, 0, 0} Etest Etest_center Etest_scale

theorem Etest_shared_zero : shared Etest 0 = 1 / 3 := by
  have h := Tmain.1 0
  rw [h]
  norm_num [Etest, Fin.sum_univ_three, Fintype.card_fin]

theorem Etest_shared_one : shared Etest 1 = -1 / 3 := by
  have h := Tmain.1 1
  rw [h]
  norm_num [Etest, Fin.sum_univ_three, Fintype.card_fin]

theorem Etest_specific_pt : specific Etest (0, 0) = 2 / 3 := by
  have h := Tmain.2.1 (0, 0)
  have e00 : Etest (0, 0) = 1 := by simp [Etest]
  rw [e00, Etest_shared_zero] at h
  linarith

theorem Etest_grand_mean :
    (∑ p, Etest p) / ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 3) : ℝ)) = 0 :=
  Tmain.2.2.1

theorem Etest_resid_sums : ∀ i, ∑ c, specific Etest (i, c) = 0 :=
  Tmain.2.2.2.1

theorem Etest_orth : (∑ p : Fin 2 × Fin 3, shared Etest p.1 * specific Etest p) = 0 :=
  Tmain.2.2.2.2.1

theorem Etest_total_ss : (∑ p, Etest p ^ 2) = 6 := by
  norm_num [Etest, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]

theorem Etest_between_ss :
    (Fintype.card (Fin 3) : ℝ) * (∑ i, shared Etest i ^ 2) = 2 / 3 := by
  rw [Fin.sum_univ_two, Etest_shared_zero, Etest_shared_one]
  norm_num [Fintype.card_fin]

theorem Etest_within_ss : (∑ p, specific Etest p ^ 2) = 16 / 3 := by
  have h := Tmain.2.2.2.2.2.1
  rw [Etest_total_ss, Etest_between_ss] at h
  linarith

/-- Constant genotype on the one-point sample space. -/
def tgenotype : Unit → Fin 2 → Fin 1 → ℝ := fun _ _ _ => 1

/-- Constant shared effect. -/
def tbeta : Fin 1 → ℝ := fun _ => 2

/-- Context effect recording the context index. -/
def tgamma : Fin 3 → Fin 1 → ℝ := fun c _ => (c.val : ℝ)

/-- Constant noise array reusing `Etest`. -/
def tnoise : Unit → Fin 2 × Fin 3 → ℝ := fun _ => Etest

theorem tgenotype_meas :
    ∀ i, AEMeasurable (fun ω => tgenotype ω i) (Measure.dirac () : Measure Unit) := by
  intro i
  unfold tgenotype
  exact aemeasurable_const

theorem tnoise_meas :
    ∀ i, AEMeasurable (fun ω c => tnoise ω (i, c)) (Measure.dirac () : Measure Unit) := by
  intro i
  simp only [tnoise]
  exact aemeasurable_const

theorem tindep :
    ∀ i, IndepFun (fun ω c => tnoise ω (i, c)) (fun ω => tgenotype ω i)
      (Measure.dirac () : Measure Unit) := by
  intro i
  simp only [tnoise]
  exact indepFun_const_left _ _

/-- The model part of the decomposition on the one-point space. -/
abbrev tmodel :=
  Tmain.2.2.2.2.2.2 Unit (Measure.dirac ()) (Fin 1) tgenotype tbeta tgamma tnoise
    tgenotype_meas tnoise_meas tindep

theorem tmean_value : meanEffect tgamma 0 = 1 := by
  have h := tmodel.1 0
  rw [h]
  norm_num [tgamma, Fin.sum_univ_three, Fintype.card_fin]

theorem tshift_model :
    ∀ ω, geneticExpression (tgenotype ω) (tbeta + fun _ => 1)
        (fun c => tgamma c - fun _ => 1) (tnoise ω) =
      geneticExpression (tgenotype ω) tbeta tgamma (tnoise ω) :=
  (tmodel.2.2.2.1 (fun _ => 1)).1

theorem tshift_dev :
    ∀ c, (tgamma c - fun _ => 1) - meanEffect (fun c => tgamma c - fun _ => 1) =
      tgamma c - meanEffect tgamma :=
  (tmodel.2.2.2.1 (fun _ => 1)).2

theorem tsmodel_value (ω : Unit) :
    shared (geneticExpression (tgenotype ω) tbeta tgamma (tnoise ω)) 0 = 10 / 3 := by
  have h := tmodel.2.1 ω 0
  rw [h]
  simp only [tnoise]
  rw [Etest_shared_zero]
  norm_num [dotProduct, Pi.add_apply, tmean_value, tgenotype, tbeta]

end DomainsTest.Biology.MultiContextExpression
