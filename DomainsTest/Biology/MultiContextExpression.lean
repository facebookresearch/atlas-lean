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
`6 = 2 / 3 + 16 / 3`, and the mean-effect value, a shared-effect value, a specific-effect value
and the shift identities of the `geneticExpression` model on a one-point sample space. A second
instance on a two-individual by two-context array exercises the exchangeable-noise case on the
two-point sample space with the uniform measure: square integrability, exchangeability under
both context permutations, variance `1` and correlation `-1`, from which the theorem gives
covariance `-1` and specific-noise variance `1`.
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

theorem tspec_value :
    specific (geneticExpression (tgenotype ()) tbeta tgamma (tnoise ())) (0, 0) = -1 / 3 := by
  have h := tmodel.2.2.1 () 0 0
  rw [h]
  simp only [tnoise]
  rw [Etest_specific_pt]
  have hdot : dotProduct (tgenotype () 0) (tgamma 0 - meanEffect tgamma) = -1 := by
    norm_num [dotProduct, Fin.sum_univ_one, tgenotype, tgamma, Pi.sub_apply, tmean_value]
  rw [hdot]
  norm_num

/-- A centered, scaled two-individual by two-context expression array. -/
def E2test : Fin 2 × Fin 2 → ℝ :=
  fun p => ![![(1 : ℝ), 1], ![(-1 : ℝ), -1]] p.1 p.2

theorem E2test_center : ∀ c, (∑ i, E2test (i, c)) / (Fintype.card (Fin 2) : ℝ) = 0 := by
  intro c
  fin_cases c <;> norm_num [E2test, Fin.sum_univ_two, Fintype.card_fin]

theorem E2test_scale : ∀ c, (∑ i, E2test (i, c) ^ 2) / (Fintype.card (Fin 2) : ℝ) = 1 := by
  intro c
  fin_cases c <;> norm_num [E2test, Fin.sum_univ_two, Fintype.card_fin]

/-- The decomposition instantiated on `E2test`. -/
abbrev T2main :=
  between_within_decomposition.{0, 0, 0, 0} E2test E2test_center E2test_scale

/-- The uniform probability measure on the two-point sample space. -/
noncomputable def bmeas : Measure Bool := ((2 : ENNReal)⁻¹) • Measure.count

instance : IsProbabilityMeasure bmeas := ⟨by
  simp only [bmeas, smul_apply, smul_eq_mul]
  rw [Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

theorem bmeas_singleton (b : Bool) : bmeas {b} = (2 : ENNReal)⁻¹ := by
  simp [bmeas, smul_apply, smul_eq_mul]

theorem bmeas_real (b : Bool) : bmeas.real {b} = 1 / 2 := by
  simp only [Measure.real_def, bmeas_singleton]
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

theorem bmeas_map_not : Measure.map Bool.not bmeas = bmeas := by
  rw [Measure.ext_iff_singleton]
  intro b
  have hnot : Measurable Bool.not := Measurable.of_discrete
  rw [Measure.map_apply hnot (measurableSet_singleton b)]
  have hb : b = true ∨ b = false := by cases b <;> simp
  rcases hb with rfl | rfl
  · rw [show Bool.not ⁻¹' {true} = {false} from by ext x; cases x <;> simp,
      bmeas_singleton, bmeas_singleton]
  · rw [show Bool.not ⁻¹' {false} = {true} from by ext x; cases x <;> simp,
      bmeas_singleton, bmeas_singleton]

/-- Rademacher sign on the two-point space: `1` on `true`, `-1` on `false`. -/
def bsign : Bool → ℝ := fun ω => if ω then 1 else -1

theorem bsign_aemeas : AEMeasurable bsign bmeas := AEMeasurable.of_discrete

theorem bsign_memLp : MemLp bsign 2 bmeas := by
  apply MemLp.of_bound bsign_aemeas.aestronglyMeasurable 1
  apply ae_of_all
  intro b
  cases b <;> norm_num [bsign]

theorem bsign_integrable : Integrable bsign bmeas := by
  apply Integrable.of_bound bsign_aemeas.aestronglyMeasurable 1
  apply ae_of_all
  intro b
  cases b <;> norm_num [bsign]

theorem bsign_mean : ∫ ω, bsign ω ∂bmeas = 0 := by
  rw [integral_fintype bsign_integrable, Fintype.sum_bool, bmeas_real, bmeas_real]
  simp [bsign, smul_eq_mul]

theorem bsign_variance : variance bsign bmeas = 1 := by
  rw [variance_eq_integral bsign_aemeas, bsign_mean]
  have hint : Integrable (fun ω => (bsign ω - 0) ^ 2) bmeas := by
    apply Integrable.of_bound AEMeasurable.of_discrete.aestronglyMeasurable 1
    apply ae_of_all
    intro b
    cases b <;> norm_num [bsign]
  rw [integral_fintype hint, Fintype.sum_bool, bmeas_real, bmeas_real]
  simp [bsign, smul_eq_mul]
  norm_num

/-- Exchangeable two-context noise: the sign on context `0`, its negation on context `1`. -/
def bnoise : Bool → Fin 2 × Fin 2 → ℝ :=
  fun ω p => if p.2 = 0 then bsign ω else -bsign ω

theorem bnoise_at_zero (ω : Bool) (i : Fin 2) : bnoise ω (i, 0) = bsign ω := by
  simp [bnoise]

theorem bnoise_at_one (ω : Bool) (i : Fin 2) : bnoise ω (i, 1) = -bsign ω := by
  simp [bnoise]

theorem bnoise_zero_eq (i : Fin 2) : (fun ω => bnoise ω (i, 0)) = bsign :=
  funext fun ω => bnoise_at_zero ω i

theorem bnoise_one_eq (i : Fin 2) : (fun ω => bnoise ω (i, 1)) = -bsign := by
  funext ω
  simp [bnoise_at_one, Pi.neg_apply]

theorem bnoise_memLp (i : Fin 2) (c : Fin 2) :
    MemLp (fun ω => bnoise ω (i, c)) 2 bmeas := by
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hc with rfl | rfl
  · rw [bnoise_zero_eq]
    exact bsign_memLp
  · rw [bnoise_one_eq]
    exact bsign_memLp.neg

theorem bnoise_var (i : Fin 2) (c : Fin 2) :
    variance (fun ω => bnoise ω (i, c)) bmeas = 1 := by
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hc with rfl | rfl
  · rw [bnoise_zero_eq]
    exact bsign_variance
  · rw [bnoise_one_eq, variance_neg]
    exact bsign_variance

theorem bnoise_cov01 (i : Fin 2) :
    covariance (fun ω => bnoise ω (i, 0)) (fun ω => bnoise ω (i, 1)) bmeas = -1 := by
  rw [bnoise_zero_eq i, bnoise_one_eq i, covariance_neg_right,
    covariance_self bsign_aemeas, bsign_variance]

theorem bnoise_cov10 (i : Fin 2) :
    covariance (fun ω => bnoise ω (i, 1)) (fun ω => bnoise ω (i, 0)) bmeas = -1 := by
  rw [covariance_comm]
  exact bnoise_cov01 i

theorem bnoise_corr (i : Fin 2) (c c' : Fin 2) (hne : c ≠ c') :
    covariance (fun ω => bnoise ω (i, c)) (fun ω => bnoise ω (i, c')) bmeas /
      (Real.sqrt (variance (fun ω => bnoise ω (i, c)) bmeas) *
        Real.sqrt (variance (fun ω => bnoise ω (i, c')) bmeas)) = -1 := by
  have hc : c = 0 ∨ c = 1 := by omega
  have hc' : c' = 0 ∨ c' = 1 := by omega
  rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;>
    simp_all [bnoise_cov01, bnoise_cov10, bnoise_var, Real.sqrt_one]

theorem bnoise_comp_not (i : Fin 2) :
    (fun ω c => bnoise ω (i, Equiv.swap 0 1 c)) =
      (fun ω c => bnoise ω (i, c)) ∘ Bool.not := by
  funext ω c
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hc with rfl | rfl <;> cases ω <;>
    simp [bnoise, bsign, Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem bnoise_exchangeable (i : Fin 2) (π : Equiv.Perm (Fin 2)) :
    IdentDistrib (fun ω c => bnoise ω (i, c)) (fun ω c => bnoise ω (i, π c)) bmeas bmeas := by
  have h0 : π 0 = 0 ∨ π 0 = 1 := by omega
  rcases h0 with h0 | h0
  · have hπ : π = 1 := by
      rw [Equiv.ext_iff]
      intro c
      have hc : c = 0 ∨ c = 1 := by omega
      rcases hc with rfl | rfl
      · simpa using h0
      · have h1 : π 1 = 0 ∨ π 1 = 1 := by omega
        rcases h1 with h1 | h1
        · exfalso
          exact π.injective.ne (by decide : (1 : Fin 2) ≠ 0) (by rw [h1, h0])
        · simpa using h1
    subst hπ
    exact IdentDistrib.refl AEMeasurable.of_discrete
  · have hπ : π = Equiv.swap 0 1 := by
      rw [Equiv.ext_iff]
      intro c
      have hc : c = 0 ∨ c = 1 := by omega
      rcases hc with rfl | rfl
      · simpa using h0
      · have h1 : π 1 = 0 ∨ π 1 = 1 := by omega
        rcases h1 with h1 | h1
        · simpa using h1
        · exfalso
          exact π.injective.ne (by decide : (1 : Fin 2) ≠ 0) (by rw [h1, h0])
    subst hπ
    rw [bnoise_comp_not]
    have hX : Measurable (fun ω c => bnoise ω (i, c)) := Measurable.of_discrete
    have hnot : Measurable Bool.not := Measurable.of_discrete
    refine ⟨AEMeasurable.of_discrete, AEMeasurable.of_discrete, ?_⟩
    rw [← Measure.map_map hX hnot, bmeas_map_not]

/-- Constant genotype on the two-point sample space. -/
def bgen : Bool → Fin 2 → Fin 1 → ℝ := fun _ _ _ => 1

/-- Constant shared effect. -/
def bbeta : Fin 1 → ℝ := fun _ => 0

/-- Constant context effect. -/
def bgamma : Fin 2 → Fin 1 → ℝ := fun _ _ => 0

theorem bgen_meas : ∀ i, AEMeasurable (fun ω => bgen ω i) bmeas := by
  intro i
  unfold bgen
  exact aemeasurable_const

theorem bnoise_meas : ∀ i, AEMeasurable (fun ω c => bnoise ω (i, c)) bmeas := fun _ =>
  AEMeasurable.of_discrete

theorem bindep :
    ∀ i, IndepFun (fun ω c => bnoise ω (i, c)) (fun ω => bgen ω i) bmeas := by
  intro i
  unfold bgen
  exact indepFun_const_right _ _

/-- The model part of the decomposition on the two-point space. -/
abbrev bmodel :=
  T2main.2.2.2.2.2.2 Bool bmeas (Fin 1) bgen bbeta bgamma bnoise
    bgen_meas bnoise_meas bindep

/-- The exchangeable-noise conclusions at variance `1` and correlation `-1`. -/
abbrev bprob :=
  bmodel.2.2.2.2 1 (-1) zero_lt_one bnoise_memLp bnoise_exchangeable bnoise_var bnoise_corr

theorem bcorr_cov :
    covariance (fun ω => bnoise ω (0, 0)) (fun ω => bnoise ω (0, 1)) bmeas = -1 := by
  have h := bprob.1 0 0 1 (by decide)
  simpa using h

theorem bspec_var :
    variance (fun ω => specific (bnoise ω) (0, 0)) bmeas = 1 := by
  have h := bprob.2.1 0 0
  norm_num [Fintype.card_fin] at h
  exact h

end DomainsTest.Biology.MultiContextExpression
