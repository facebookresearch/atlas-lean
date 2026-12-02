/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.FamilialRelativeRiskExplained

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.NormNum

/-!
# Tests for the proportion of familial relative risk explained

* Values of `proportionExplained`: with `λ = e`, two variants at `p = 1/2` with estimates `1`, `2`
  and standard errors `0`, `1` explain `1`; with estimate `0` and standard error `1` the value is
  negative; it is `0` at `λ ∈ {-1, 0, 1}` and for the empty set; over all variants it is the
  estimate that `familialRelativeRisk_explained_logAdditive` writes out.
* The decimal values `6322/6241 ≈ 1.013` and `exp((ln 2)² / 4) ≈ 1.128`.
* `familialRelativeRisk_proportionExplained_estimate` applies to estimates taking the values
  `β ± τ` with probability `1/2` each, and its strict winner's-curse inequality applies to the
  estimate `1 ± 1` selected when its square exceeds `1`.
* The log-risk score of `familialRelativeRisk_proportionExplained_model` is a polygenic score
  (`polygenicScore`), and the theorem applies to two independent loci on the product of their
  Hardy–Weinberg genotype spaces.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
open WantedExt.Biology.StatisticalGenetics.RischRecurrenceWanted
open MathlibExt.Biology.StatisticalGenetics.PearsonLimit
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg
open Domains.Biology.StatisticalGenetics.RischRecurrenceLogAdditive
open Domains.Biology.StatisticalGenetics.FamilialRelativeRiskExplained
open Domains.Biology.StatisticalGenetics.PolygenicTransmission (alleleCount polygenicScore)

namespace DomainsTest.Biology.StatisticalGenetics.FamilialRelativeRiskExplained

/-- Two variants at `p = 1/2` with estimates `1`, `2` and standard errors `0`, `1`, and `λ = e`:
`(1/4 · (1 - 0) + 1/4 · (4 - 1)) / 1 = 1`. -/
example : proportionExplained ![1 / 2, 1 / 2] ![1, 2] ![0, 1] (Real.exp 1) univ = 1 := by
  simp [proportionExplained, Fin.sum_univ_two]
  norm_num

/-- An estimate `0` with standard error `1` gives a negative value for `λ = 2`. -/
example : proportionExplained ![1 / 2] ![0] ![1] 2 univ = -(1 / 4) / Real.log 2 ∧
    proportionExplained ![1 / 2] ![0] ![1] 2 univ < 0 := by
  have h : proportionExplained ![1 / 2] ![0] ![1] 2 univ = -(1 / 4) / Real.log 2 := by
    simp [proportionExplained]
    norm_num
  refine ⟨h, ?_⟩
  rw [h]
  exact div_neg_of_neg_of_pos (by norm_num) (Real.log_pos one_lt_two)

/-- The degenerate cases: `λ ∈ {-1, 0, 1}` and the empty set. -/
example {ι : Type*} (p b τ : ι → ℝ) (V : Finset ι) (lam : ℝ) :
    proportionExplained p b τ (-1) V = 0 ∧ proportionExplained p b τ 0 V = 0 ∧
      proportionExplained p b τ 1 V = 0 ∧ proportionExplained p b τ lam ∅ = 0 :=
  ⟨proportionExplained_eq_zero_of_mem p b τ (Or.inl rfl) V,
    proportionExplained_eq_zero_of_mem p b τ (Or.inr (Or.inl rfl)) V,
    proportionExplained_one p b τ V, proportionExplained_empty p b τ lam⟩

/-- Over all the variants, `proportionExplained` is the estimate that
`familialRelativeRisk_explained_logAdditive` writes out. -/
example {ι : Type*} [Fintype ι] (p b τ : ι → ℝ) (lam : ℝ) :
    proportionExplained p b τ lam univ =
      (∑ i, p i * (1 - p i) * (b i ^ 2 - τ i ^ 2)) / Real.log lam :=
  rfl

/-- `6322/6241 ≈ 1.013`. -/
example : (1.0125 : ℝ) < 6322 / 6241 ∧ (6322 / 6241 : ℝ) < 1.0135 := by
  norm_num

/-- `exp((ln 2)² / 4) ≈ 1.128`. -/
example : (1.1275 : ℝ) < Real.exp (Real.log 2 ^ 2 / 4) ∧
    Real.exp (Real.log 2 ^ 2 / 4) < 1.1285 := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hx₀ : (0.12011 : ℝ) < Real.log 2 ^ 2 / 4 := by nlinarith
  have hx₁ : Real.log 2 ^ 2 / 4 < (0.12012 : ℝ) := by nlinarith
  constructor
  · have h := Real.sum_le_exp_of_nonneg (x := Real.log 2 ^ 2 / 4) (by linarith) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, pow_zero, pow_one, zero_add] at h
    nlinarith
  · have h := Real.exp_bound (x := Real.log 2 ^ 2 / 4)
      (by rw [abs_le]; constructor <;> linarith) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one, zero_add, Nat.succ_eq_add_one] at h
    rw [abs_le] at h
    rw [abs_of_pos (by linarith)] at h
    nlinarith [h.2]

/-! ### The estimate theorem on concrete estimates -/

/-- The uniform law on a finite type, as a measure. -/
private noncomputable abbrev unif (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α] :
    Measure α :=
  (PMF.uniformFintype α).toMeasure

private theorem integral_unif_bool (f : Bool → ℝ) :
    ∫ ω, f ω ∂unif Bool = (f true + f false) / 2 := by
  rw [PMF.integral_eq_sum]
  simp
  ring

/-- The estimate taking the values `β + τ` and `β - τ` with probability `1/2` each. -/
private def twoPoint (β τ : ℝ) (ω : Bool) : ℝ := if ω then β + τ else β - τ

private theorem twoPoint_mean (β τ : ℝ) : (unif Bool)[twoPoint β τ] = β := by
  rw [integral_unif_bool]
  simp only [twoPoint, ↓reduceIte, Bool.false_eq_true]
  ring

private theorem twoPoint_variance (β τ : ℝ) : variance (twoPoint β τ) (unif Bool) = τ ^ 2 := by
  rw [variance_eq_sub .of_discrete, twoPoint_mean, integral_unif_bool]
  simp [twoPoint]
  ring

/-- Two variants at `p = 1/2` with two-point estimates: the estimate has mean
`(1/4 · β₀² + 1/4 · β₁²) / ln λ`. -/
example (β τ : Fin 2 → ℝ) (lam : ℝ) :
    (unif Bool)[fun ω => proportionExplained (fun _ => 1 / 2) (fun i => twoPoint (β i) (τ i) ω)
      τ lam univ] = (1 / 4 * β 0 ^ 2 + 1 / 4 * β 1 ^ 2) / Real.log lam := by
  obtain ⟨-, ⟨-, h⟩, -, -⟩ := familialRelativeRisk_proportionExplained_estimate
    (V := univ) (p := fun _ => 1 / 2) (β := β) (τ := τ) (μ := unif Bool)
    (βhat := fun i => twoPoint (β i) (τ i)) (fun _ _ => by norm_num) (fun _ _ => .of_discrete)
    (fun i _ => twoPoint_mean (β i) (τ i)) (fun i _ => twoPoint_variance (β i) (τ i)) lam
  rw [h, Fin.sum_univ_two]
  norm_num

private theorem unif_bool_select : unif Bool {ω | (1 : ℝ) < twoPoint 1 1 ω ^ 2} = 2⁻¹ := by
  have h : {ω : Bool | (1 : ℝ) < twoPoint 1 1 ω ^ 2} = {true} := by
    ext ω
    cases ω <;> norm_num [twoPoint]
  rw [h, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply]
  simp

/-- The winner's curse at one variant with `p = 1/2`, `β = 1`, `τ = 1` and `λ = 2`: the estimate
`β̂ ∈ {2, 0}` is selected when `β̂² > 1`, with probability `1/2`, and the selected estimate has a
larger mean than the true share of the selected set. -/
example : (unif Bool)[fun ω => (∑ _i ∈ (univ : Finset (Fin 1)) with 1 < twoPoint 1 1 ω ^ 2,
      1 / 2 * (1 - 1 / 2) * (1 : ℝ) ^ 2) / Real.log 2] <
    (unif Bool)[fun ω => proportionExplained (fun _ : Fin 1 => 1 / 2) (fun _ => twoPoint 1 1 ω)
      (fun _ => 1) 2 {_i ∈ univ | 1 < twoPoint 1 1 ω ^ 2}] := by
  obtain ⟨-, -, -, h⟩ := familialRelativeRisk_proportionExplained_estimate
    (V := univ) (p := fun _ : Fin 1 => 1 / 2) (β := fun _ => 1) (τ := fun _ => 1)
    (μ := unif Bool) (βhat := fun _ => twoPoint 1 1) (fun _ _ => by norm_num)
    (fun _ _ => .of_discrete) (fun _ _ => twoPoint_mean 1 1) (fun _ _ => twoPoint_variance 1 1)
    2
  refine (h (fun _ _ => Measurable.of_discrete) one_lt_two (fun _ => 1)).2 ⟨0, mem_univ _, ?_, ?_⟩
  · rw [unif_bool_select]
    simp
  · rw [unif_bool_select]
    exact ENNReal.inv_lt_one.2 ENNReal.one_lt_two

/-! ### The model theorem on two independent loci -/

/-- The log-risk score of `familialRelativeRisk_proportionExplained_model` is the polygenic score
of `Domains.Biology.StatisticalGenetics.PolygenicTransmission` when the variants are `Fin M`. -/
example {M : ℕ} (β : Fin M → ℝ) (x : Fin M → Bool × Bool) :
    polygenicScore β x = ∑ i, β i * (alleleCount (x i) : ℝ) :=
  rfl

/-- Two loci whose parental genotypes are uniform on `Bool × Bool`, on the product of their
genotype spaces: the coordinates are independent with the offspring laws. -/
example (β : Fin 2 → ℝ) :
    let Q : Fin 2 → PMF (Bool × Bool) := fun _ => PMF.uniformFintype (Bool × Bool)
    let ν : Measure (Fin 2 → Bool × Bool) := Measure.pi fun i => (offspring (Q i)).toMeasure
    variance (fun ω => ∑ i, β i * (alleleCount (ω i) : ℝ)) ν =
      ∑ i, 2 * (gamete (Q i) true).toReal * (1 - (gamete (Q i) true).toReal) * β i ^ 2 := by
  intro Q ν
  have hX : ∀ i, HasLaw (fun ω : Fin 2 → Bool × Bool => ω i) (offspring (Q i)).toMeasure ν :=
    fun i => ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hind : iIndepFun (fun i (ω : Fin 2 → Bool × Bool) => ω i) ν :=
    iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  exact (familialRelativeRisk_proportionExplained_model univ β (fun _ => rfl) hX hind).2.1.1

end DomainsTest.Biology.StatisticalGenetics.FamilialRelativeRiskExplained
