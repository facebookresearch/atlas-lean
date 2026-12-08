/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.XChromosomalHWE
public import MathlibExt.Probability.Distributions.Multinomial
public import MathlibExt.Probability.Statistics.DeltaMethod
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.CDF
import MathlibExt.Probability.Statistics.MultinomialProportionsCLT
import MathlibExt.Probability.Statistics.ExactTests.MultinomialTotals
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Asymptotics of the equivalence test of Hardy–Weinberg equilibrium for X-chromosomal SNPs

Wellek and Ziegler's test of goodness of fit of an X-chromosomal SNP to Hardy–Weinberg
equilibrium samples `n₁` females and `n₂` males independently: the female genotype counts follow
the multinomial law `Mult(n₁; π)` and the number of `A` alleles among the males follows the
binomial law `Bin(n₂, pY)` (`sampleLaw`). Let `N = n₁ + n₂ → ∞` with `n₁ / N → lam ∈ (0, 1)`,
for positive genotype probabilities `π` and `0 < pY < 1`. Then:

* the plug-in estimators of the two signed components `Δ_f^±` and `Δ_m^±`, centred and scaled
  by `√N`, converge jointly to independent centred normal variables with variances
  `σ_f² = femaleVar π lam` and `σ_m² = sexVar π pY lam` (Proposition 1);
* if `Δ > 0`, the plug-in distance `Δ̂`, centred and scaled by `√N`, converges to a centred
  normal variable with variance `τ² = distVar π pY lam` (Proposition 2);
* the test that rejects `Δ ≥ ε` when `Δ̂ + z_{1-α} τ̂ / √N < ε` (`Rejects`) has asymptotic level
  `α`: its rejection probability tends to `α` at `Δ = ε` and to `0` at `Δ > ε`;
* at `0 < Δ < ε` the rejection probability tends to `1`, and at every `Δ > 0` it differs from
  `Φ(√N (ε - Δ) / τ - z_{1-α})` by a quantity tending to `0`, with `Φ` the standard normal
  distribution function.

## Main definitions

* `sampleLaw`: the joint law of the female genotype counts and the male allele count.

## Main results

* `tendstoInDistribution_diseqHat`: Proposition 1, the joint limit of the two components.
* `tendstoInDistribution_distHat`: Proposition 2, the limit of the distance.
* `tendsto_rejects_of_eq_margin`, `tendsto_rejects_of_margin_lt`, `eventually_rejects_le`: the
  test has asymptotic level `α`.
* `tendsto_rejects_of_lt_margin`, `tendsto_rejects_sub_cdf`: the rejection probability under
  parameters with `Δ > 0`.

## Implementation notes

The proofs run on a space of independent draws, a sequence of female genotypes and a sequence
of male alleles, with the counts of the first `n₁` and `n₂` draws; the law of these counts is
`sampleLaw`, so the limits transfer to it. Each sample obeys the multinomial central limit
theorem `multinomial_proportions_clt`, and since the samples are independent the relative
frequencies converge jointly, by Lévy's continuity theorem. The delta method
`TendstoInDistribution.delta_method` then gives Proposition 1, with the limit identified
through characteristic functions, and Proposition 2 from Proposition 1. The results on the test
use the consistency of `τ̂`, Slutsky's theorem and the portmanteau theorem. The critical value
`z = z_{1-α}` enters through `cdf (gaussianReal 0 1) z = 1 - α`.

## References

* S. Wellek and A. Ziegler, *Testing for goodness rather than lack of fit of an X-chromosomal
  SNP to the Hardy-Weinberg model*, PLoS ONE 14(2) (2019) e0212344, the version of record
  (CC BY 4.0) read on PubMed Central (PMC6383894): Materials and methods, "Interval estimation
  and testing procedure", Eqs. (10)–(19) and Propositions 1 and 2, and "Planning a study under a
  non-null alternative".
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal unitInterval Matrix

namespace Domains.Biology.PopulationGenetics.XChromosomalHWEAsymptotics

open Domains.Biology.PopulationGenetics.XChromosomalHWE
open MathlibExt.Probability.Statistics.ExactTests (hasLaw_counts_multinomial
  measureReal_counts_eq_multinomialReal)

/-! ### Convergence in distribution: general facts -/

section General

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P']

private theorem tendstoInDistribution_comp_tendsto {X : ℕ → Ω → E} {Z : Ω' → E}
    (h : TendstoInDistribution X atTop Z (fun _ => P) P') {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) :
    TendstoInDistribution (fun k => X (m k)) atTop Z (fun _ => P) P' where
  forall_aemeasurable k := h.forall_aemeasurable (m k)
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := h.tendsto.comp hm

private theorem tendstoInDistribution_congr_eventually {X Y : ℕ → Ω → E} {Z : Ω' → E}
    (h : TendstoInDistribution X atTop Z (fun _ => P) P') (hXY : ∀ᶠ k in atTop, X k = Y k)
    (hY : ∀ k, AEMeasurable (Y k) P) :
    TendstoInDistribution Y atTop Z (fun _ => P) P' where
  forall_aemeasurable := hY
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := h.tendsto.congr' (hXY.mono fun k hk => Subtype.ext (by
    simp only [hk]))

private theorem tendstoInDistribution_congr_limit {X : ℕ → Ω → E} {Z : Ω' → E}
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {Z' : Ω'' → E} (h : TendstoInDistribution X atTop Z (fun _ => P) P')
    (hZ' : AEMeasurable Z' P'') (hlaw : P'.map Z = P''.map Z') :
    TendstoInDistribution X atTop Z' (fun _ => P) P'' where
  forall_aemeasurable := h.forall_aemeasurable
  aemeasurable_limit := hZ'
  tendsto := by
    have ha : (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure E) =
        ⟨P''.map Z', inferInstance⟩ := Subtype.ext hlaw
    rw [← ha]
    exact h.tendsto

/-- Transfer along maps with given laws. -/
private theorem tendstoInDistribution_of_map_eq {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {μ : ℕ → Measure Ω}
    [∀ k, IsProbabilityMeasure (μ k)] {C : ℕ → Ω₀ → Ω} (hC : ∀ k, Measurable (C k))
    (hμ : ∀ k, P₀.map (C k) = μ k) {S : ℕ → Ω → E} (hS : ∀ k, Measurable (S k)) {Z : Ω' → E}
    (h : TendstoInDistribution (fun k ω => S k (C k ω)) atTop Z (fun _ => P₀) P') :
    TendstoInDistribution S atTop Z μ P' where
  forall_aemeasurable k := (hS k).aemeasurable
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := by
    have h' := h.tendsto
    refine h'.congr fun k => Subtype.ext ?_
    change P₀.map (fun ω => S k (C k ω)) = (μ k).map (S k)
    rw [← hμ k, Measure.map_map (hS k) (hC k)]
    rfl

omit [IsProbabilityMeasure P] in
/-- A deterministic sequence converging to `c` converges to `c` in probability. -/
private theorem tendstoInMeasure_const_seq' {F : Type*} [SeminormedAddCommGroup F]
    {a : ℕ → F} {c : F} (ha : Tendsto a atTop (𝓝 c)) :
    TendstoInMeasure P (fun n (_ : Ω) => a n) atTop (fun _ => c) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.1 ha).eventually (gt_mem_nhds hε)]
    with n hn
  simp [hn.not_ge]

end General

/-! ### Joint convergence of independent components -/

section Joint

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem tendstoInDistribution_toLp_of_indepFun {X : ℕ → Ω → E} {Y : ℕ → Ω → F}
    {μ : Measure E} {ν : Measure F} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hX : TendstoInDistribution X atTop id (fun _ => P) μ)
    (hY : TendstoInDistribution Y atTop id (fun _ => P) ν)
    (hXY : ∀ n, IndepFun (X n) (Y n) P) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (X n ω, Y n ω)) atTop id (fun _ => P)
      ((μ.prod ν).map (WithLp.toLp 2)) := by
  refine TendstoInDistribution.of_tendsto_charFun (fun n => ?_) aemeasurable_id fun t => ?_
  · exact (MeasurableEquiv.toLp 2 (E × F)).measurable.comp_aemeasurable
      ((hX.forall_aemeasurable n).prodMk (hY.forall_aemeasurable n))
  · have h1 := hX.tendsto_charFun (WithLp.ofLp t).1
    have h2 := hY.tendsto_charFun (WithLp.ofLp t).2
    rw [Measure.map_id] at h1 h2
    rw [Measure.map_id, charFun_prod]
    refine (h1.mul h2).congr fun n => ?_
    exact ((indepFun_iff_charFun_prod (hX.forall_aemeasurable n)
      (hY.forall_aemeasurable n)).1 (hXY n) t).symm

end Joint

/-! ### The sampling model -/

section Model

variable {π : Fin 3 → ℝ}

/-- The law of one female genotype. -/
private noncomputable def genotypePMF (h0 : ∀ j, 0 ≤ π j) (h1 : ∑ j, π j = 1) : PMF (Fin 3) :=
  PMF.ofFintype (fun j => ENNReal.ofReal (π j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => h0 j, h1, ENNReal.ofReal_one])

/-- Independent female genotypes. -/
private noncomputable abbrev femaleDraws (h0 : ∀ j, 0 ≤ π j) (h1 : ∑ j, π j = 1) :
    Measure (ℕ → Fin 3) :=
  Measure.infinitePi fun _ => (genotypePMF h0 h1).toMeasure

/-- The law of one male allele, `true` for `A`. -/
private noncomputable def allelePMF (pY : I) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then (pY : ℝ) else 1 - pY)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => by
      split_ifs
      · exact pY.2.1
      · linarith [pY.2.2]]
    simp)

/-- Independent male alleles, `true` for `A`. -/
private noncomputable abbrev maleDraws (pY : I) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ => (allelePMF pY).toMeasure

/-- The female genotype counts of the first `n` draws. -/
private def fcount (n : ℕ) (ω : ℕ → Fin 3) : Fin 3 → ℕ :=
  fun j => #{k ∈ range n | ω k = j}

/-- The number of `A` alleles among the first `n` male draws. -/
private def mcount (n : ℕ) (ω : ℕ → Bool) : ℕ :=
  #{k ∈ range n | ω k = true}

private theorem measurable_count {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [DecidableEq α] (n : ℕ) (a : α) : Measurable fun ω : ℕ → α => #{k ∈ range n | ω k = a} := by
  have h : (fun ω : ℕ → α => #{k ∈ range n | ω k = a}) =
      fun ω => ∑ k ∈ range n, if ω k = a then 1 else 0 := by
    funext ω
    rw [Finset.card_filter]
  rw [h]
  refine Finset.measurable_sum _ fun k _ => Measurable.ite ?_ measurable_const measurable_const
  change MeasurableSet ((fun ω : ℕ → α => ω k) ⁻¹' {a})
  exact measurable_pi_apply k (measurableSet_singleton a)

private theorem measurable_fcount (n : ℕ) : Measurable (fcount n) :=
  measurable_pi_iff.2 fun j => measurable_count n j

private theorem measurable_mcount (n : ℕ) : Measurable (mcount n) :=
  measurable_count n true

private theorem femaleDraws_real (h0 : ∀ j, 0 ≤ π j) (h1 : ∑ j, π j = 1) (k : ℕ) (j : Fin 3) :
    (femaleDraws h0 h1).real {ω | ω k = j} = π j := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ => (genotypePMF h0 h1).toMeasure) k
  have hset : {ω : ℕ → Fin 3 | ω k = j} = (fun ω => ω k) ⁻¹' {j} := rfl
  rw [femaleDraws, hset, measureReal_def, ← Measure.map_apply hmp.measurable
    (measurableSet_singleton j), hmp.map_eq, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton j), genotypePMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (h0 j)]

private theorem iIndepFun_femaleDraws (h0 : ∀ j, 0 ≤ π j) (h1 : ∑ j, π j = 1) :
    iIndepFun (fun k (ω : ℕ → Fin 3) => ω k) (femaleDraws h0 h1) :=
  iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id

private theorem maleDraws_real (pY : I) (k : ℕ) (b : Bool) :
    (maleDraws pY).real {ω | ω k = b} = if b then (pY : ℝ) else 1 - pY := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ => (allelePMF pY).toMeasure) k
  have hset : {ω : ℕ → Bool | ω k = b} = (fun ω => ω k) ⁻¹' {b} := rfl
  rw [maleDraws, hset, measureReal_def, ← Measure.map_apply hmp.measurable
    (measurableSet_singleton b), hmp.map_eq, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton b), allelePMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  split_ifs
  · exact pY.2.1
  · linarith [pY.2.2]

private theorem iIndepFun_maleDraws (pY : I) :
    iIndepFun (fun k (ω : ℕ → Bool) => ω k) (maleDraws pY) :=
  iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id

/-- The female counts are multinomial. -/
private theorem map_fcount (h0 : ∀ j, 0 ≤ π j) (h1 : ∑ j, π j = 1) (n : ℕ) :
    (femaleDraws h0 h1).map (fcount n) = (multinomial n π h0 h1).toMeasure :=
  (hasLaw_counts_multinomial (μ := femaleDraws h0 h1) (X := fun k ω => ω k)
    (fun k => measurable_pi_apply k) (iIndepFun_femaleDraws h0 h1) (femaleDraws_real h0 h1)
    h0 h1 n).map_eq

/-- The male counts are binomial. -/
private theorem map_mcount (pY : I) (n : ℕ) : (maleDraws pY).map (mcount n) = Bin(n, pY) := by
  set p : Bool → ℝ := fun b => if b then (pY : ℝ) else 1 - pY with hp_def
  have hcount := measureReal_counts_eq_multinomialReal (μ := maleDraws pY)
    (X := fun k ω => ω k) (p := p) (fun k => measurable_pi_apply k) (iIndepFun_maleDraws pY)
    (fun k b => maleDraws_real pY k b) n
  refine Measure.ext_of_measureReal_singleton fun k => ?_
  rw [map_measureReal_apply (measurable_mcount n) (measurableSet_singleton k),
    binomial_real_singleton]
  by_cases hk : k ≤ n
  · set x : Bool → ℕ := fun b => if b then k else n - k with hx
    have hset : mcount n ⁻¹' {k} = {ω | ∀ b, #{j ∈ range n | ω j = b} = x b} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, mcount]
      constructor
      · intro h b
        cases b
        · have htot := Finset.card_filter_add_card_filter_not (s := range n)
            (fun j => ω j = true)
          simp only [card_range, Bool.not_eq_true] at htot
          simp only [hx, Bool.false_eq_true, ↓reduceIte]
          omega
        · simpa [hx] using h
      · intro h
        simpa [hx] using h true
    rw [hset, hcount x, multinomialReal_eq_factorial_div (by
      simp only [Fintype.sum_bool, hx, ↓reduceIte, Bool.false_eq_true]
      omega)]
    simp only [Fintype.prod_bool, hx, hp_def, ↓reduceIte, Bool.false_eq_true]
    rw [Nat.cast_choose ℝ hk]
    field_simp
  · have hset : mcount n ⁻¹' {k} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h
      have := Finset.card_filter_le (range n) fun j => ω j = true
      simp only [card_range] at this
      rw [mcount] at h
      omega
    rw [hset, measureReal_empty, Nat.choose_eq_zero_of_lt (by omega)]
    simp

end Model

/-! ### The central limit theorems of the two samples -/

section CLT

variable {π : Fin 3 → ℝ}

/-- The covariance matrix of one female genotype indicator. -/
private noncomputable abbrev femaleCov (π : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal π - Matrix.vecMulVec π π

private theorem identDistrib_eval {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (n : ℕ) :
    IdentDistrib (fun ω : ℕ → α => ω n) (fun ω => ω 0) (Measure.infinitePi fun _ => ν)
      (Measure.infinitePi fun _ => ν) where
  aemeasurable_fst := (measurable_pi_apply n).aemeasurable
  aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
  map_eq := by
    rw [(measurePreserving_eval_infinitePi (fun _ => ν) n).map_eq,
      (measurePreserving_eval_infinitePi (fun _ => ν) 0).map_eq]

private theorem sum_basisFun_eq {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (ω : ℕ → α) :
    (n : ℝ)⁻¹ • ∑ k ∈ range n, EuclideanSpace.basisFun α ℝ (ω k) =
      WithLp.toLp 2 (fun a => (#{k ∈ range n | ω k = a} : ℝ) / n) := by
  ext a
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
    EuclideanSpace.basisFun_apply]
  rw [div_eq_inv_mul]
  congr 1
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [PiLp.single_apply, eq_comm]

/-- The central limit theorem of the female sample. -/
private theorem tendstoInDistribution_female (h0 : ∀ j, 0 ≤ π j) (h1 : ∑ j, π j = 1) :
    (femaleCov π).PosSemidef ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        (WithLp.toLp 2 (freqHat n (fcount n ω)) - WithLp.toLp 2 π)) atTop id
        (fun _ => femaleDraws h0 h1) (multivariateGaussian 0 (femaleCov π)) := by
  obtain ⟨-, -, hpsd, -, -, hclt, -⟩ := multinomial_proportions_clt (Ω := ℕ → Fin 3)
    (P := femaleDraws h0 h1) (fun k ω => ω k) π h1 (femaleDraws_real h0 h1 0)
    (iIndepFun_femaleDraws h0 h1) (identDistrib_eval _)
  refine ⟨hpsd, tendstoInDistribution_congr_eventually hclt (Eventually.of_forall fun n => ?_)
    fun n => ?_⟩
  · funext ω
    rw [sum_basisFun_eq]
    rfl
  · exact ((measurable_of_countable (fun x : Fin 3 → ℕ => √(n : ℝ) •
      (WithLp.toLp 2 (freqHat n x) - WithLp.toLp 2 π))).comp (measurable_fcount n)).aemeasurable

/-- The probabilities of the two male alleles. -/
private noncomputable abbrev alleleProb (pY : I) : Bool → ℝ :=
  fun b => if b then (pY : ℝ) else 1 - pY

/-- The central limit theorem of the male sample. -/
private theorem tendstoInDistribution_male (pY : I) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * (freqYHat n (mcount n ω) - pY)) atTop id
      (fun _ => maleDraws pY) (gaussianReal 0 ((pY : ℝ) * (1 - pY)).toNNReal) := by
  have hsum : ∑ b, alleleProb pY b = 1 := by simp [alleleProb]
  obtain ⟨-, -, hpsd, -, -, hclt, -⟩ := multinomial_proportions_clt (Ω := ℕ → Bool)
    (P := maleDraws pY) (fun k ω => ω k) (alleleProb pY) hsum (maleDraws_real pY 0)
    (iIndepFun_maleDraws pY) (identDistrib_eval _)
  have hproj := hclt.continuous_comp (g := fun v : EuclideanSpace ℝ Bool => v true)
    (by fun_prop)
  have hlaw : (multivariateGaussian 0 (Matrix.diagonal (alleleProb pY) -
      Matrix.vecMulVec (alleleProb pY) (alleleProb pY))).map ((fun v : EuclideanSpace ℝ Bool =>
        v true) ∘ id) = (gaussianReal 0 ((pY : ℝ) * (1 - pY)).toNNReal).map id := by
    rw [Function.comp_id, Measure.map_id,
      (measurePreserving_eval_multivariateGaussian hpsd (i := true)).map_eq]
    have hC : (Matrix.diagonal (alleleProb pY) - Matrix.vecMulVec (alleleProb pY)
        (alleleProb pY)) true true = (pY : ℝ) * (1 - pY) := by
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.vecMulVec_apply,
        alleleProb, ↓reduceIte]
      ring
    rw [hC]
    rfl
  refine tendstoInDistribution_congr_limit (tendstoInDistribution_congr_eventually hproj
    (Eventually.of_forall fun n => ?_) fun n => ?_) aemeasurable_id hlaw
  · funext ω
    simp only [Function.comp_apply, sum_basisFun_eq, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, alleleProb, ite_true, freqYHat, mcount]
  · exact ((measurable_of_countable (fun y : ℕ => √(n : ℝ) * (freqYHat n y - pY))).comp
      (measurable_mcount n)).aemeasurable

end CLT

/-! ### The joint sample -/

section Joint2

variable {π : Fin 3 → ℝ}

/-- The parameter space of the plug-in estimators. -/
local notation "W" => WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ)

/-- Independent female genotypes and male alleles. -/
private noncomputable abbrev jointDraws (h0 : ∀ j, 0 ≤ π j) (h1 : ∑ j, π j = 1) (pY : I) :
    Measure ((ℕ → Fin 3) × (ℕ → Bool)) :=
  (femaleDraws h0 h1).prod (maleDraws pY)

/-- The relative frequencies of the first `n₁` female and `n₂` male draws. -/
private noncomputable def thetaHat (n₁ n₂ : ℕ) (ω : (ℕ → Fin 3) × (ℕ → Bool)) : W :=
  WithLp.toLp 2 (WithLp.toLp 2 (freqHat n₁ (fcount n₁ ω.1)), freqYHat n₂ (mcount n₂ ω.2))

/-- The parameter estimated by `thetaHat`. -/
private noncomputable def theta (π : Fin 3 → ℝ) (pY : ℝ) : W :=
  WithLp.toLp 2 (WithLp.toLp 2 π, pY)

private theorem measurable_thetaHat (n₁ n₂ : ℕ) : Measurable (thetaHat n₁ n₂) := by
  have h : thetaHat n₁ n₂ = (fun c : (Fin 3 → ℕ) × ℕ => (WithLp.toLp 2
      (WithLp.toLp 2 (freqHat n₁ c.1), freqYHat n₂ c.2) : W)) ∘
      fun ω => (fcount n₁ ω.1, mcount n₂ ω.2) := rfl
  rw [h]
  exact (measurable_of_countable _).comp
    (((measurable_fcount n₁).comp measurable_fst).prodMk
      ((measurable_mcount n₂).comp measurable_snd))

private theorem tendstoInDistribution_lift_fst {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Ω₁ Ω₂ Ω' : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace Ω'] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {P' : Measure Ω'} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    [IsProbabilityMeasure P'] {X : ℕ → Ω₁ → E} {Z : Ω' → E} (hX : ∀ k, Measurable (X k))
    (h : TendstoInDistribution X atTop Z (fun _ => P₁) P') :
    TendstoInDistribution (fun k ω => X k (ω : Ω₁ × Ω₂).1) atTop Z (fun _ => P₁.prod P₂) P' where
  forall_aemeasurable k := ((hX k).comp measurable_fst).aemeasurable
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := by
    refine h.tendsto.congr fun k => Subtype.ext ?_
    change P₁.map (X k) = (P₁.prod P₂).map (X k ∘ Prod.fst)
    rw [← Measure.map_map (hX k) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

private theorem tendstoInDistribution_lift_snd {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Ω₁ Ω₂ Ω' : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace Ω'] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {P' : Measure Ω'} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    [IsProbabilityMeasure P'] {X : ℕ → Ω₂ → E} {Z : Ω' → E} (hX : ∀ k, Measurable (X k))
    (h : TendstoInDistribution X atTop Z (fun _ => P₂) P') :
    TendstoInDistribution (fun k ω => X k (ω : Ω₁ × Ω₂).2) atTop Z (fun _ => P₁.prod P₂) P' where
  forall_aemeasurable k := ((hX k).comp measurable_snd).aemeasurable
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := by
    refine h.tendsto.congr fun k => Subtype.ext ?_
    change P₂.map (X k) = (P₁.prod P₂).map (X k ∘ Prod.snd)
    rw [← Measure.map_map (hX k) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]

/-- Facts about sample sizes whose female proportion tends to `lam ∈ (0, 1)`. -/
private theorem sampleSizes {n₁ n₂ : ℕ → ℕ} {lam : ℝ} (hl₀ : 0 < lam) (hl₁ : lam < 1)
    (hN : Tendsto (fun k => n₁ k + n₂ k) atTop atTop)
    (hlam : Tendsto (fun k => (n₁ k : ℝ) / (n₁ k + n₂ k)) atTop (𝓝 lam)) :
    Tendsto n₁ atTop atTop ∧ Tendsto n₂ atTop atTop ∧
      (∀ᶠ k in atTop, 0 < n₁ k ∧ 0 < n₂ k) ∧
      Tendsto (fun k => √((n₁ k : ℝ) + n₂ k) / √(n₁ k : ℝ)) atTop (𝓝 (√lam)⁻¹) ∧
      Tendsto (fun k => √((n₁ k : ℝ) + n₂ k) / √(n₂ k : ℝ)) atTop (𝓝 (√(1 - lam))⁻¹) := by
  have hNr : Tendsto (fun k => ((n₁ k : ℝ) + n₂ k)) atTop atTop := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hN
    refine this.congr fun k => ?_
    simp
  have hNpos : ∀ᶠ k in atTop, 0 < (n₁ k : ℝ) + n₂ k := hNr.eventually_gt_atTop 0
  have hlam₂ : Tendsto (fun k => (n₂ k : ℝ) / (n₁ k + n₂ k)) atTop (𝓝 (1 - lam)) := by
    refine (tendsto_const_nhds.sub hlam).congr' ?_
    filter_upwards [hNpos] with k hk
    field_simp
    ring
  have hn₁r : Tendsto (fun k => (n₁ k : ℝ)) atTop atTop := by
    refine (hlam.pos_mul_atTop hl₀ hNr).congr' ?_
    filter_upwards [hNpos] with k hk
    field_simp
  have hn₂r : Tendsto (fun k => (n₂ k : ℝ)) atTop atTop := by
    refine (hlam₂.pos_mul_atTop (by linarith) hNr).congr' ?_
    filter_upwards [hNpos] with k hk
    field_simp
  have hn₁ : Tendsto n₁ atTop atTop := tendsto_natCast_atTop_iff.1 hn₁r
  have hn₂ : Tendsto n₂ atTop atTop := tendsto_natCast_atTop_iff.1 hn₂r
  have hpos : ∀ᶠ k in atTop, 0 < n₁ k ∧ 0 < n₂ k :=
    (hn₁.eventually_gt_atTop 0).and (hn₂.eventually_gt_atTop 0)
  have hratio : ∀ {m : ℕ → ℕ} {c : ℝ}, 0 < c →
      Tendsto (fun k => (m k : ℝ) / (n₁ k + n₂ k)) atTop (𝓝 c) →
      Tendsto (fun k => √((n₁ k : ℝ) + n₂ k) / √(m k : ℝ)) atTop (𝓝 (√c)⁻¹) := by
    intro m c hc hm
    have h := ((Real.continuous_sqrt.tendsto c).comp hm).inv₀ (Real.sqrt_pos.2 hc).ne'
    refine h.congr' ?_
    filter_upwards [hNpos] with k hk
    simp only [Function.comp_apply]
    rw [Real.sqrt_div' _ hk.le, inv_div]
  exact ⟨hn₁, hn₂, hpos, hratio hl₀ hlam, hratio (by linarith) hlam₂⟩

/-- The rescaling of the joint limit to the total sample size. -/
private noncomputable def rescale (lam : ℝ) (w : W) : W :=
  WithLp.toLp 2 ((√lam)⁻¹ • (WithLp.ofLp w).1, (√(1 - lam))⁻¹ * (WithLp.ofLp w).2)

/-- The joint central limit theorem of the relative frequencies, scaled by the total sample size. -/
private theorem tendstoInDistribution_thetaHat (h0 : ∀ j, 0 ≤ π j) (h1 : ∑ j, π j = 1)
    (pY : I) {n₁ n₂ : ℕ → ℕ} {lam : ℝ} (hl₀ : 0 < lam) (hl₁ : lam < 1)
    (hN : Tendsto (fun k => n₁ k + n₂ k) atTop atTop)
    (hlam : Tendsto (fun k => (n₁ k : ℝ) / (n₁ k + n₂ k)) atTop (𝓝 lam)) :
    TendstoInDistribution (fun k ω => √((n₁ k : ℝ) + n₂ k) •
        (thetaHat (n₁ k) (n₂ k) ω - theta π pY)) atTop (rescale lam)
      (fun _ => jointDraws h0 h1 pY)
      (((multivariateGaussian 0 (femaleCov π)).prod
        (gaussianReal 0 ((pY : ℝ) * (1 - pY)).toNNReal)).map (WithLp.toLp 2)) := by
  obtain ⟨hn₁, hn₂, hpos, ha, hb⟩ := sampleSizes hl₀ hl₁ hN hlam
  set F : ℕ → (ℕ → Fin 3) → EuclideanSpace ℝ (Fin 3) := fun n ω => √(n : ℝ) •
    (WithLp.toLp 2 (freqHat n (fcount n ω)) - WithLp.toLp 2 π) with hF_def
  set M : ℕ → (ℕ → Bool) → ℝ := fun n ω => √(n : ℝ) * (freqYHat n (mcount n ω) - pY)
    with hM_def
  have hFm : ∀ n, Measurable (F n) := fun n =>
    (measurable_of_countable (fun x : Fin 3 → ℕ => √(n : ℝ) •
      (WithLp.toLp 2 (freqHat n x) - WithLp.toLp 2 π))).comp (measurable_fcount n)
  have hMm : ∀ n, Measurable (M n) := fun n =>
    (measurable_of_countable (fun y : ℕ => √(n : ℝ) * (freqYHat n y - pY))).comp
      (measurable_mcount n)
  have hF := tendstoInDistribution_lift_fst (P₂ := maleDraws pY) (fun k => hFm (n₁ k))
    (tendstoInDistribution_comp_tendsto (tendstoInDistribution_female h0 h1).2 hn₁)
  have hM := tendstoInDistribution_lift_snd (P₁ := femaleDraws h0 h1) (fun k => hMm (n₂ k))
    (tendstoInDistribution_comp_tendsto (tendstoInDistribution_male pY) hn₂)
  have hind : ∀ k, IndepFun (fun ω : (ℕ → Fin 3) × (ℕ → Bool) => F (n₁ k) ω.1)
      (fun ω => M (n₂ k) ω.2) (jointDraws h0 h1 pY) := fun k =>
    indepFun_prod (hFm (n₁ k)) (hMm (n₂ k))
  have hJ := tendstoInDistribution_toLp_of_indepFun hF hM hind
  have hS := hJ.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun q : W × (ℝ × ℝ) => (WithLp.toLp 2 (q.2.1 • (WithLp.ofLp q.1).1,
      q.2.2 * (WithLp.ofLp q.1).2) : W)) (by fun_prop)
    (tendstoInMeasure_const_seq' (P := jointDraws h0 h1 pY) (ha.prodMk_nhds hb))
    (fun _ => aemeasurable_const)
  refine tendstoInDistribution_congr_eventually hS ?_ fun k => ?_
  · filter_upwards [hpos] with k hk
    funext ω
    have h₁ : (√(n₁ k : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hk.1)).ne'
    have h₂ : (√(n₂ k : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hk.2)).ne'
    have e₁ : √((n₁ k : ℝ) + n₂ k) / √(n₁ k : ℝ) * √(n₁ k : ℝ) = √((n₁ k : ℝ) + n₂ k) :=
      div_mul_cancel₀ _ h₁
    have e₂ : √((n₁ k : ℝ) + n₂ k) / √(n₂ k : ℝ) * √(n₂ k : ℝ) = √((n₁ k : ℝ) + n₂ k) :=
      div_mul_cancel₀ _ h₂
    apply WithLp.ofLp_injective
    simp only [hF_def, hM_def, thetaHat, theta, WithLp.ofLp_smul, WithLp.ofLp_sub]
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, Prod.fst_sub, smul_smul, e₁]
    · simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul, ← mul_assoc, e₂]
  · have hc : Continuous fun c : W => √((n₁ k : ℝ) + n₂ k) • (c - theta π pY) := by
      fun_prop
    exact (hc.measurable.comp (measurable_thetaHat _ _)).aemeasurable


/-- The two signed components as a function of the relative frequencies. -/
private noncomputable def diseqMap (w : W) : ℝ × ℝ :=
  (femaleDiseq (WithLp.ofLp (WithLp.ofLp w).1),
    sexDiseq (WithLp.ofLp (WithLp.ofLp w).1) (WithLp.ofLp w).2)

/-- A female coordinate of the relative frequencies. -/
private noncomputable def cL (j : Fin 3) : W →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)

/-- The male coordinate of the relative frequencies. -/
private noncomputable def yL : W →L[ℝ] ℝ :=
  WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 3)) ℝ

private theorem cL_apply (j : Fin 3) (w : W) : cL j w = WithLp.ofLp (WithLp.ofLp w).1 j := rfl

private theorem yL_apply (w : W) : yL w = (WithLp.ofLp w).2 := rfl

/-- The derivative of `diseqMap` at the parameter. -/
private noncomputable def diseqDeriv (π : Fin 3 → ℝ) (pY : ℝ) : W →L[ℝ] ℝ × ℝ :=
  ((π 1)⁻¹ • cL 1 - (2 : ℝ)⁻¹ • ((π 0)⁻¹ • cL 0 + (π 2)⁻¹ • cL 2)).prod
    (((femaleAlleleFreq π)⁻¹ + (1 - femaleAlleleFreq π)⁻¹) • (cL 0 + (2 : ℝ)⁻¹ • cL 1) -
      (pY⁻¹ + (1 - pY)⁻¹) • yL)

private theorem hasFDerivAt_diseqMap {pY : ℝ} (hπ : ∀ j, 0 < π j) (h1 : ∑ j, π j = 1)
    (hY₀ : 0 < pY) (hY₁ : pY < 1) :
    HasFDerivAt diseqMap (diseqDeriv π pY) (theta π pY) := by
  have hp₀ : 0 < femaleAlleleFreq π := by
    rw [femaleAlleleFreq]
    linarith [hπ 0, hπ 1]
  have hp₁ : femaleAlleleFreq π < 1 := by
    rw [femaleAlleleFreq]
    rw [Fin.sum_univ_three] at h1
    linarith [hπ 1, hπ 2]
  have hc : ∀ j, cL j (theta π pY) = π j := fun j => rfl
  have hy : yL (theta π pY) = pY := rfl
  have hlog : ∀ j, HasFDerivAt (fun w => Real.log (cL j w)) ((π j)⁻¹ • cL j) (theta π pY) :=
    fun j => by
      have := (cL j).hasFDerivAt.log (x := theta π pY) (by rw [hc]; exact (hπ j).ne')
      rwa [hc] at this
  have hf : HasFDerivAt (fun w => Real.log (cL 1 w) - (2 : ℝ)⁻¹ * (Real.log (cL 0 w) +
      Real.log (cL 2 w)) - Real.log 2)
      ((π 1)⁻¹ • cL 1 - (2 : ℝ)⁻¹ • ((π 0)⁻¹ • cL 0 + (π 2)⁻¹ • cL 2)) (theta π pY) :=
    ((hlog 1).sub (((hlog 0).add (hlog 2)).const_mul _)).sub_const _
  set pL : W →L[ℝ] ℝ := cL 0 + (2 : ℝ)⁻¹ • cL 1 with hpL
  have hpθ : pL (theta π pY) = femaleAlleleFreq π := by
    simp only [hpL, _root_.add_apply, _root_.smul_apply, hc,
      smul_eq_mul, femaleAlleleFreq]
    ring
  have hlp : HasFDerivAt (fun w => Real.log (pL w)) ((femaleAlleleFreq π)⁻¹ • pL)
      (theta π pY) := by
    have := pL.hasFDerivAt.log (x := theta π pY) (by rw [hpθ]; exact hp₀.ne')
    rwa [hpθ] at this
  have hlq : HasFDerivAt (fun w => Real.log (1 - pL w)) ((1 - femaleAlleleFreq π)⁻¹ • -pL)
      (theta π pY) := by
    have := (pL.hasFDerivAt.const_sub 1).log (x := theta π pY)
      (by rw [hpθ]; exact (sub_pos.2 hp₁).ne')
    rwa [hpθ] at this
  have hly : HasFDerivAt (fun w => Real.log (yL w)) (pY⁻¹ • yL) (theta π pY) := by
    have := yL.hasFDerivAt.log (x := theta π pY) (by rw [hy]; exact hY₀.ne')
    rwa [hy] at this
  have hlz : HasFDerivAt (fun w => Real.log (1 - yL w)) ((1 - pY)⁻¹ • -yL) (theta π pY) := by
    have := (yL.hasFDerivAt.const_sub 1).log (x := theta π pY)
      (by rw [hy]; exact (sub_pos.2 hY₁).ne')
    rwa [hy] at this
  have hm := ((hlp.sub hlq).sub hly).add hlz
  have hfun : diseqMap = fun w => (Real.log (cL 1 w) - (2 : ℝ)⁻¹ * (Real.log (cL 0 w) +
      Real.log (cL 2 w)) - Real.log 2, Real.log (pL w) - Real.log (1 - pL w) -
      Real.log (yL w) + Real.log (1 - yL w)) := by
    funext w
    simp only [diseqMap, femaleDiseq, sexDiseq, femaleAlleleFreq, cL_apply, yL_apply, hpL,
      _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    congr 1
    · ring
    · ring_nf
  rw [hfun]
  convert hf.prodMk hm using 1
  ext w
  · simp [diseqDeriv]
  · simp only [diseqDeriv, ContinuousLinearMap.prod_apply, _root_.sub_apply,
      _root_.add_apply, _root_.smul_apply,
      _root_.neg_apply, smul_eq_mul, hpL]
    ring

private theorem quadForm_femaleCov (v : Fin 3 → ℝ) :
    v ⬝ᵥ (femaleCov π) *ᵥ v = ∑ j, π j * v j ^ 2 - (∑ j, π j * v j) ^ 2 := by
  simp only [femaleCov, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.vecMulVec_apply, Fin.sum_univ_three]
  simp
  ring

/-- The real identity behind the limit covariance. -/
private theorem limitVar_identity {π : Fin 3 → ℝ} {pY lam t1 t2 : ℝ} (hπ : ∀ j, 0 < π j)
    (h1 : ∑ j, π j = 1) (hY₀ : 0 < pY) (hY₁ : pY < 1) (hl₀ : 0 < lam) (hl₁ : lam < 1) :
    let p := femaleAlleleFreq π
    let κ := p⁻¹ + (1 - p)⁻¹
    let κY := pY⁻¹ + (1 - pY)⁻¹
    let a := (√lam)⁻¹
    let b := (√(1 - lam))⁻¹
    let u : Fin 3 → ℝ := ![a * (t1 * (-(2 : ℝ)⁻¹ * (π 0)⁻¹) + t2 * κ),
      a * (t1 * (π 1)⁻¹ + t2 * κ * (2 : ℝ)⁻¹), a * (t1 * (-(2 : ℝ)⁻¹ * (π 2)⁻¹))]
    let v := -(b * t2 * κY)
    (∑ j, π j * u j ^ 2 - (∑ j, π j * u j) ^ 2) + pY * (1 - pY) * v ^ 2 =
      femaleVar π lam * t1 ^ 2 + sexVar π pY lam * t2 ^ 2 := by
  intro p κ κY a b u v
  have h0 := hπ 0
  have h1' := hπ 1
  have h2 := hπ 2
  rw [Fin.sum_univ_three] at h1
  have hp : p = π 0 + π 1 / 2 := rfl
  have hp₀ : 0 < p := by rw [hp]; linarith
  have hp₁ : p < 1 := by rw [hp]; linarith
  have hκ : κ = 1 / (p * (1 - p)) := by
    simp only [κ]
    field_simp [(sub_pos.2 hp₁).ne']
    ring
  have hκY : κY = 1 / (pY * (1 - pY)) := by
    simp only [κY]
    field_simp [(sub_pos.2 hY₁).ne']
    ring
  have ha : a ^ 2 = 1 / lam := by
    simp only [a, inv_pow, Real.sq_sqrt hl₀.le, one_div]
  have hb : b ^ 2 = 1 / (1 - lam) := by
    simp only [b, inv_pow, Real.sq_sqrt (sub_pos.2 hl₁).le, one_div]
  have hπ2 : π 2 = 1 - π 0 - π 1 := by linarith
  have hsum1 : ∑ j, π j * u j = a * t2 * κ * p := by
    simp only [Fin.sum_univ_three, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hp]
    field_simp
    ring
  have hsum2 : ∑ j, π j * u j ^ 2 = a ^ 2 * (t1 ^ 2 * (1 / (4 * π 0) + 1 / π 1 + 1 / (4 * π 2))
      + t2 ^ 2 * κ ^ 2 * (π 0 + π 1 / 4)) := by
    simp only [Fin.sum_univ_three, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  rw [hsum1, hsum2]
  simp only [v, femaleVar, sexVar]
  rw [show femaleAlleleFreq π = p from rfl]
  have hv : (b * t2 * κY) ^ 2 = b ^ 2 * t2 ^ 2 * κY ^ 2 := by ring
  rw [neg_sq, hv, hb, hκY, show (a * t2 * κ * p) ^ 2 = a ^ 2 * t2 ^ 2 * κ ^ 2 * p ^ 2 by ring,
    ha, hκ]
  have hq : 1 - π 1 = π 0 + π 2 := by linarith
  rw [hq]
  have hl₁' : (1 - lam) ≠ 0 := (sub_pos.2 hl₁).ne'
  have hY₁' : (1 - pY) ≠ 0 := (sub_pos.2 hY₁).ne'
  have hp₁' : (1 - p) ≠ 0 := (sub_pos.2 hp₁).ne'
  field_simp
  ring

private theorem femaleVar_pos (hπ : ∀ j, 0 < π j) (h1 : ∑ j, π j = 1) {lam : ℝ}
    (hl₀ : 0 < lam) : 0 < femaleVar π lam := by
  have h0 := hπ 0
  have h1' := hπ 1
  have h2 := hπ 2
  rw [Fin.sum_univ_three] at h1
  rw [femaleVar]
  have : 0 < 1 - π 1 := by linarith
  positivity

private theorem sexVar_pos (hπ : ∀ j, 0 < π j) (h1 : ∑ j, π j = 1) {pY lam : ℝ}
    (hY₀ : 0 < pY) (hY₁ : pY < 1) (hl₀ : 0 < lam) (hl₁ : lam < 1) : 0 < sexVar π pY lam := by
  have h0 := hπ 0
  have h1' := hπ 1
  have h2 := hπ 2
  rw [Fin.sum_univ_three] at h1
  have hvar : π 0 + π 1 / 4 - femaleAlleleFreq π ^ 2 = π 0 * (1 - femaleAlleleFreq π) ^ 2 +
      π 1 * (1 / 2 - femaleAlleleFreq π) ^ 2 + π 2 * femaleAlleleFreq π ^ 2 := by
    rw [femaleAlleleFreq]
    have : π 2 = 1 - π 0 - π 1 := by linarith
    rw [this]
    ring
  rw [sexVar, hvar]
  have : 0 < 1 - lam := by linarith
  have : 0 < 1 - pY := by linarith
  positivity

/-- **The limit law of the two components.** The image of the joint limit under the derivative of
`diseqMap` is the product of two centred normal laws with variances `σ_f²` and `σ_m²`. -/
private theorem map_diseqDeriv_rescale (hπ : ∀ j, 0 < π j) (h1 : ∑ j, π j = 1) {pY : I}
    (hY₀ : 0 < (pY : ℝ)) (hY₁ : (pY : ℝ) < 1) {lam : ℝ} (hl₀ : 0 < lam) (hl₁ : lam < 1)
    (hpsd : (femaleCov π).PosSemidef) :
    (((multivariateGaussian 0 (femaleCov π)).prod
        (gaussianReal 0 ((pY : ℝ) * (1 - pY)).toNNReal)).map (WithLp.toLp 2)).map
        (fun w => diseqDeriv π pY (rescale lam w)) =
      (gaussianReal 0 (femaleVar π lam).toNNReal).prod
        (gaussianReal 0 (sexVar π pY lam).toNNReal) := by
  set N3 := multivariateGaussian 0 (femaleCov π) with hN3
  set N1 := gaussianReal 0 ((pY : ℝ) * (1 - pY)).toNNReal with hN1
  have hcont : Continuous fun w : W => diseqDeriv π pY (rescale lam w) := by
    unfold rescale
    fun_prop
  rw [← charFun_eq_prod_iff]
  intro t
  set t1 := (WithLp.ofLp t).1
  set t2 := (WithLp.ofLp t).2
  set p := femaleAlleleFreq π with hp_def
  set κ := p⁻¹ + (1 - p)⁻¹ with hκ_def
  set κY := (pY : ℝ)⁻¹ + (1 - (pY : ℝ))⁻¹ with hκY_def
  set a := (√lam)⁻¹ with ha_def
  set b := (√(1 - lam))⁻¹ with hb_def
  set u : Fin 3 → ℝ := ![a * (t1 * (-(2 : ℝ)⁻¹ * (π 0)⁻¹) + t2 * κ),
    a * (t1 * (π 1)⁻¹ + t2 * κ * (2 : ℝ)⁻¹), a * (t1 * (-(2 : ℝ)⁻¹ * (π 2)⁻¹))] with hu
  set v : ℝ := -(b * t2 * κY) with hv
  have hinner : ∀ w : W, inner ℝ (WithLp.toLp 2 (diseqDeriv π pY (rescale lam w))) t =
      inner ℝ w (WithLp.toLp 2 (WithLp.toLp 2 u, v) : W) := by
    intro w
    simp only [WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_three,
      RCLike.inner_apply, conj_trivial, diseqDeriv, ContinuousLinearMap.prod_apply,
      _root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, cL_apply, yL_apply,
      rescale, PiLp.smul_apply]
    simp only [hu, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hv, hκ_def, hκY_def, hp_def, ha_def, hb_def,
      femaleAlleleFreq]
    ring
  have hcf : charFun ((((N3.prod N1).map (WithLp.toLp 2)).map
      (fun w => diseqDeriv π pY (rescale lam w))).map (WithLp.toLp 2)) t =
      charFun ((N3.prod N1).map (WithLp.toLp 2)) (WithLp.toLp 2 (WithLp.toLp 2 u, v)) := by
    have hto : Measurable (WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ)) :=
      (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurable
    rw [Measure.map_map hto hcont.measurable,
      charFun_apply, charFun_apply, integral_map (hto.comp hcont.measurable).aemeasurable
        (by fun_prop)]
    simp_rw [Function.comp_apply]
    exact integral_congr_ae (ae_of_all _ fun w => by
      simp only
      rw [hinner w])
  rw [hcf, charFun_prod, WithLp.ofLp_toLp, charFun_multivariateGaussian hpsd,
    charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal]
  have hId : u ⬝ᵥ femaleCov π *ᵥ u + (pY : ℝ) * (1 - pY) * v ^ 2 =
      femaleVar π lam * t1 ^ 2 + sexVar π pY lam * t2 ^ 2 := by
    have h := limitVar_identity (t1 := t1) (t2 := t2) hπ h1 hY₀ hY₁ hl₀ hl₁
    rw [quadForm_femaleCov]
    exact h
  have hσF := (femaleVar_pos hπ h1 hl₀).le
  have hσM := (sexVar_pos hπ h1 hY₀ hY₁ hl₀ hl₁).le
  have hpq : (0 : ℝ) ≤ (pY : ℝ) * (1 - pY) := mul_nonneg hY₀.le (by linarith)
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, mul_zero, zero_sub,
    Real.coe_toNNReal _ hσF, Real.coe_toNNReal _ hσM, Real.coe_toNNReal _ hpq]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hc := congrArg (fun r : ℝ => (r : ℂ)) hId
  push_cast at hc ⊢
  linear_combination (-(1 : ℂ) / 2) * hc

private theorem measurable_comp_thetaHat {β : Type*} [MeasurableSpace β] (G : W → β)
    (n₁ n₂ : ℕ) : Measurable fun ω => G (thetaHat n₁ n₂ ω) := by
  have h : (fun ω => G (thetaHat n₁ n₂ ω)) = (fun c : (Fin 3 → ℕ) × ℕ => G (WithLp.toLp 2
      (WithLp.toLp 2 (freqHat n₁ c.1), freqYHat n₂ c.2))) ∘
      fun ω => (fcount n₁ ω.1, mcount n₂ ω.2) := rfl
  rw [h]
  exact (measurable_of_countable _).comp
    (((measurable_fcount n₁).comp measurable_fst).prodMk
      ((measurable_mcount n₂).comp measurable_snd))

/-- **Proposition 1 on the sampling space.** -/
private theorem tendstoInDistribution_diseqMap (hπ : ∀ j, 0 < π j) (h1 : ∑ j, π j = 1)
    {pY : I} (hY₀ : 0 < (pY : ℝ)) (hY₁ : (pY : ℝ) < 1) {n₁ n₂ : ℕ → ℕ} {lam : ℝ}
    (hl₀ : 0 < lam) (hl₁ : lam < 1) (hN : Tendsto (fun k => n₁ k + n₂ k) atTop atTop)
    (hlam : Tendsto (fun k => (n₁ k : ℝ) / (n₁ k + n₂ k)) atTop (𝓝 lam)) :
    TendstoInDistribution (fun k ω => √((n₁ k : ℝ) + n₂ k) •
        (diseqMap (thetaHat (n₁ k) (n₂ k) ω) - diseqMap (theta π pY))) atTop id
      (fun _ => jointDraws (fun j => (hπ j).le) h1 pY)
      ((gaussianReal 0 (femaleVar π lam).toNNReal).prod
        (gaussianReal 0 (sexVar π pY lam).toNNReal)) := by
  have h0 : ∀ j, 0 ≤ π j := fun j => (hπ j).le
  have hR := tendstoInDistribution_thetaHat h0 h1 pY hl₀ hl₁ hN hlam
  have hr : Tendsto (fun k => √((n₁ k : ℝ) + n₂ k)) atTop atTop := by
    have hNr : Tendsto (fun k => ((n₁ k : ℝ) + n₂ k)) atTop atTop := by
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hN
      refine this.congr fun k => ?_
      simp
    exact Real.tendsto_sqrt_atTop.comp hNr
  have hd := hR.delta_method hr (hasFDerivAt_diseqMap hπ h1 hY₀ hY₁)
    (fun k => (measurable_thetaHat _ _).aemeasurable)
    (fun k => (measurable_comp_thetaHat diseqMap _ _).aemeasurable)
  refine tendstoInDistribution_congr_limit hd aemeasurable_id ?_
  rw [Measure.map_id]
  exact map_diseqDeriv_rescale hπ h1 hY₀ hY₁ hl₀ hl₁ (tendstoInDistribution_female h0 h1).1

/-- The Euclidean norm on `ℝ × ℝ`. -/
private noncomputable def euclNorm (q : ℝ × ℝ) : ℝ :=
  √(q.1 ^ 2 + q.2 ^ 2)

/-- The derivative of `euclNorm` away from the origin. -/
private noncomputable def euclNormDeriv (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (q.1 / euclNorm q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (q.2 / euclNorm q) • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem hasFDerivAt_euclNorm {q : ℝ × ℝ} (hq : 0 < euclNorm q) :
    HasFDerivAt euclNorm (euclNormDeriv q) q := by
  have hpos : q.1 ^ 2 + q.2 ^ 2 ≠ 0 := by
    intro h
    rw [euclNorm, h, Real.sqrt_zero] at hq
    exact lt_irrefl 0 hq
  have hf : HasFDerivAt (fun x : ℝ × ℝ => x.1 ^ 2 + x.2 ^ 2)
      ((2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      q := by
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).pow 2
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).pow 2
    refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    simp
  have hs : √(q.1 ^ 2 + q.2 ^ 2) ≠ 0 := by
    rw [euclNorm] at hq
    exact hq.ne'
  refine (hf.sqrt hpos).congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
  simp only [euclNormDeriv, euclNorm, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  field_simp

/-- The image of a product of two centred normal laws under a linear functional `a x + b y`. -/
private theorem map_linear_prod_gaussianReal {σ1 σ2 : ℝ} (hσ1 : 0 ≤ σ1) (hσ2 : 0 ≤ σ2)
    (a b : ℝ) :
    ((gaussianReal 0 σ1.toNNReal).prod (gaussianReal 0 σ2.toNNReal)).map
        (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) =
      gaussianReal 0 (a ^ 2 * σ1 + b ^ 2 * σ2).toNNReal := by
  set γ := (gaussianReal 0 σ1.toNNReal).prod (gaussianReal 0 σ2.toNNReal)
  set L : ℝ × ℝ →L[ℝ] ℝ := a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hto : Measurable (WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ)) :=
    (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurable
  have hinner : ∀ z : ℝ × ℝ, inner ℝ (L z) t =
      inner ℝ (WithLp.toLp 2 z) (WithLp.toLp 2 (t * a, t * b) : WithLp 2 (ℝ × ℝ)) := by
    intro z
    simp only [L, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial, _root_.add_apply,
      _root_.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    ring
  have h1 : charFun (γ.map L) t =
      charFun (γ.map (WithLp.toLp 2)) (WithLp.toLp 2 (t * a, t * b)) := by
    rw [charFun_apply, charFun_apply, integral_map L.continuous.aemeasurable (by fun_prop),
      integral_map hto.aemeasurable (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun z => by
      simp only
      rw [hinner z])
  have hab : 0 ≤ a ^ 2 * σ1 + b ^ 2 * σ2 := by positivity
  rw [h1, charFun_prod, WithLp.ofLp_toLp, charFun_gaussianReal, charFun_gaussianReal,
    charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Real.coe_toNNReal _ hσ1,
    Real.coe_toNNReal _ hσ2, Real.coe_toNNReal _ hab]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Proposition 2 on the sampling space.** -/
private theorem tendstoInDistribution_euclNorm (hπ : ∀ j, 0 < π j) (h1 : ∑ j, π j = 1)
    {pY : I} (hY₀ : 0 < (pY : ℝ)) (hY₁ : (pY : ℝ) < 1) {n₁ n₂ : ℕ → ℕ} {lam : ℝ}
    (hl₀ : 0 < lam) (hl₁ : lam < 1) (hN : Tendsto (fun k => n₁ k + n₂ k) atTop atTop)
    (hlam : Tendsto (fun k => (n₁ k : ℝ) / (n₁ k + n₂ k)) atTop (𝓝 lam))
    (hΔ : 0 < diseqDist π pY) :
    TendstoInDistribution (fun k ω => √((n₁ k : ℝ) + n₂ k) •
        (euclNorm (diseqMap (thetaHat (n₁ k) (n₂ k) ω)) - euclNorm (diseqMap (theta π pY))))
      atTop id (fun _ => jointDraws (fun j => (hπ j).le) h1 pY)
      (gaussianReal 0 (distVar π pY lam).toNNReal) := by
  have hP1 := tendstoInDistribution_diseqMap hπ h1 hY₀ hY₁ hl₀ hl₁ hN hlam
  have hr : Tendsto (fun k => √((n₁ k : ℝ) + n₂ k)) atTop atTop := by
    have hNr : Tendsto (fun k => ((n₁ k : ℝ) + n₂ k)) atTop atTop := by
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hN
      refine this.congr fun k => ?_
      simp
    exact Real.tendsto_sqrt_atTop.comp hNr
  have hd := hP1.delta_method hr (hasFDerivAt_euclNorm (q := diseqMap (theta π pY)) hΔ)
    (fun k => (measurable_comp_thetaHat diseqMap _ _).aemeasurable)
    (fun k => (measurable_comp_thetaHat (fun w => euclNorm (diseqMap w)) _ _).aemeasurable)
  refine tendstoInDistribution_congr_limit hd aemeasurable_id ?_
  rw [Measure.map_id]
  have hσF := (femaleVar_pos hπ h1 hl₀).le
  have hσM := (sexVar_pos hπ h1 hY₀ hY₁ hl₀ hl₁).le
  have hmap : (Measure.map (fun ω => euclNormDeriv (diseqMap (theta π pY)) (id ω))
      ((gaussianReal 0 (femaleVar π lam).toNNReal).prod
        (gaussianReal 0 (sexVar π pY lam).toNNReal))) =
      ((gaussianReal 0 (femaleVar π lam).toNNReal).prod
        (gaussianReal 0 (sexVar π pY lam).toNNReal)).map (euclNormDeriv (diseqMap (theta π pY))) :=
    rfl
  rw [hmap, euclNormDeriv, map_linear_prod_gaussianReal hσF hσM]
  congr 2
  have hD : euclNorm (diseqMap (theta π pY)) = diseqDist π pY := rfl
  rw [hD, distVar]
  have hsq : diseqDist π pY ^ 2 = femaleDiseq π ^ 2 + sexDiseq π pY ^ 2 := by
    rw [diseqDist, Real.sq_sqrt (by positivity)]
  have hne : diseqDist π pY ≠ 0 := hΔ.ne'
  have hne2 : femaleDiseq π ^ 2 + sexDiseq π pY ^ 2 ≠ 0 := by
    rw [← hsq]
    positivity
  simp only [diseqMap, theta, WithLp.ofLp_toLp, div_pow, ← hsq]
  field_simp

end Joint2

/-! ### Consistency -/

section Consistency

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- A sequence that converges in distribution after scaling by `r k → ∞` converges in probability to
its centre. -/
private theorem tendstoInMeasure_of_scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E} {θ : E}
    {r : ℕ → ℝ} {Z : Ω' → E}
    (h : TendstoInDistribution (fun k ω => r k • (X k ω - θ)) atTop Z (fun _ => P) P')
    (hr : Tendsto r atTop atTop) :
    TendstoInMeasure P X atTop (fun _ => θ) := by
  have hr_pos : ∀ᶠ k in atTop, 0 < r k := hr.eventually_gt_atTop 0
  have h1 : TendstoInDistribution (fun k ω => (r k)⁻¹ • (r k • (X k ω - θ))) atTop
      (fun _ => (0 : E)) (fun _ => P) P' :=
    (h.smul_of_tendstoInMeasure_const
      (tendstoInMeasure_const_seq' (tendsto_inv_atTop_zero.comp hr))
      (fun _ => aemeasurable_const)).congr (fun _ => ae_of_all _ fun _ => rfl)
      (ae_of_all _ fun ω => zero_smul ℝ (Z ω))
  have hXθ : TendstoInMeasure P (fun k ω => X k ω - θ) atTop (fun _ => 0) := by
    refine (tendstoInMeasure_of_tendstoInDistribution_const h1).congr' ?_ EventuallyEq.rfl
    filter_upwards [hr_pos] with k hk
    exact ae_of_all _ fun ω => by simp [smul_smul, inv_mul_cancel₀ hk.ne']
  rw [tendstoInMeasure_iff_norm] at hXθ ⊢
  simpa using hXθ

omit [IsProbabilityMeasure P] in
/-- Pairing a sequence converging in probability with a convergent deterministic sequence. -/
private theorem tendstoInMeasure_prodMk_seq {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {X : ℕ → Ω → E} {c : E} {a : ℕ → F} {d : F}
    (hX : TendstoInMeasure P X atTop (fun _ => c)) (ha : Tendsto a atTop (𝓝 d)) :
    TendstoInMeasure P (fun k ω => (X k ω, a k)) atTop (fun _ => (c, d)) := by
  rw [tendstoInMeasure_iff_dist] at hX ⊢
  intro ε hε
  refine (hX ε hε).congr' ?_
  filter_upwards [(Metric.tendsto_nhds.1 ha) ε hε] with k hk
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Prod.dist_eq, le_max_iff]
  constructor
  · exact fun h => Or.inl h
  · rintro (h | h)
    · exact h
    · exact absurd h (not_le.2 hk)

omit [IsProbabilityMeasure P] in
/-- Pairing two sequences converging in probability. -/
private theorem tendstoInMeasure_prodMk {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {X : ℕ → Ω → E} {Y : ℕ → Ω → F} {c : E} {d : F}
    (hX : TendstoInMeasure P X atTop (fun _ => c)) (hY : TendstoInMeasure P Y atTop (fun _ => d)) :
    TendstoInMeasure P (fun k ω => (X k ω, Y k ω)) atTop (fun _ => (c, d)) := by
  rw [tendstoInMeasure_iff_dist] at hX hY ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hX ε hε).add (hY ε hε)) (fun _ => zero_le) fun k => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Prod.dist_eq, le_max_iff] at hω
  exact hω

end Consistency

/-! ### The test -/

section Test

variable {π : Fin 3 → ℝ}

local notation "W" => WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ)

/-- The plug-in standard error as a function of the relative frequencies and the proportion of
females. -/
private noncomputable def tauMap (q : W × ℝ) : ℝ :=
  √(distVar (WithLp.ofLp (WithLp.ofLp q.1).1) (WithLp.ofLp q.1).2 q.2)

private theorem continuousAt_femaleVar {lam : ℝ} (hπ : ∀ j, 0 < π j) (hl₀ : 0 < lam) :
    ContinuousAt (fun q : (Fin 3 → ℝ) × ℝ => femaleVar q.1 q.2) (π, lam) := by
  have h0 := (hπ 0).ne'
  have h1 := (hπ 1).ne'
  have h2 := (hπ 2).ne'
  unfold femaleVar
  have hc : ∀ j : Fin 3, ContinuousAt (fun q : (Fin 3 → ℝ) × ℝ => q.1 j) (π, lam) :=
    fun j => ((continuous_apply j).comp continuous_fst).continuousAt
  refine ContinuousAt.div (((continuousAt_const.sub (hc 1)).div
    ((continuousAt_const.mul (hc 0)).mul (hc 2)) ?_).add (continuousAt_const.div (hc 1) h1))
    continuousAt_snd hl₀.ne'
  change 4 * π 0 * π 2 ≠ 0
  exact mul_ne_zero (mul_ne_zero (by norm_num) h0) h2

private theorem continuousAt_sexVar {pY lam : ℝ} (hπ : ∀ j, 0 < π j) (h1 : ∑ j, π j = 1)
    (hY₀ : 0 < pY) (hY₁ : pY < 1) (hl₀ : 0 < lam) (hl₁ : lam < 1) :
    ContinuousAt (fun q : ((Fin 3 → ℝ) × ℝ) × ℝ => sexVar q.1.1 q.1.2 q.2) ((π, pY), lam) := by
  have hp₀ : 0 < femaleAlleleFreq π := by
    rw [femaleAlleleFreq]
    linarith [hπ 0, hπ 1]
  have hp₁ : femaleAlleleFreq π < 1 := by
    rw [femaleAlleleFreq]
    rw [Fin.sum_univ_three] at h1
    linarith [hπ 1, hπ 2]
  unfold sexVar femaleAlleleFreq
  have hc : ∀ j : Fin 3, ContinuousAt (fun q : ((Fin 3 → ℝ) × ℝ) × ℝ => q.1.1 j)
      ((π, pY), lam) :=
    fun j => ((continuous_apply j).comp (continuous_fst.comp continuous_fst)).continuousAt
  have hy : ContinuousAt (fun q : ((Fin 3 → ℝ) × ℝ) × ℝ => q.1.2) ((π, pY), lam) :=
    (continuous_snd.comp continuous_fst).continuousAt
  have hl : ContinuousAt (fun q : ((Fin 3 → ℝ) × ℝ) × ℝ => q.2) ((π, pY), lam) :=
    continuous_snd.continuousAt
  have hp : ContinuousAt (fun q : ((Fin 3 → ℝ) × ℝ) × ℝ => q.1.1 0 + q.1.1 1 / 2)
      ((π, pY), lam) := (hc 0).add ((hc 1).div_const 2)
  refine ContinuousAt.add (ContinuousAt.div ((((hc 0).add ((hc 1).div_const 4)).sub
    (hp.pow 2))) ((hl.mul (hp.pow 2)).mul ((continuousAt_const.sub hp).pow 2)) ?_)
    (continuousAt_const.div ((((continuousAt_const.sub hl).mul hy).mul
      (continuousAt_const.sub hy))) ?_)
  · rw [femaleAlleleFreq] at hp₀ hp₁
    change lam * (π 0 + π 1 / 2) ^ 2 * (1 - (π 0 + π 1 / 2)) ^ 2 ≠ 0
    exact mul_ne_zero (mul_ne_zero hl₀.ne' (pow_ne_zero _ hp₀.ne'))
      (pow_ne_zero _ (sub_pos.2 hp₁).ne')
  · change (1 - lam) * pY * (1 - pY) ≠ 0
    exact mul_ne_zero (mul_ne_zero (sub_pos.2 hl₁).ne' hY₀.ne') (sub_pos.2 hY₁).ne'

private theorem continuous_euclNorm : Continuous euclNorm := by
  unfold euclNorm
  fun_prop

private theorem continuousAt_tauMap {pY lam : ℝ} (hπ : ∀ j, 0 < π j) (h1 : ∑ j, π j = 1)
    (hY₀ : 0 < pY) (hY₁ : pY < 1) (hl₀ : 0 < lam) (hl₁ : lam < 1)
    (hΔ : 0 < diseqDist π pY) : ContinuousAt tauMap (theta π pY, lam) := by
  have hD : ContinuousAt (fun q : W × ℝ => diseqMap q.1) (theta π pY, lam) :=
    (hasFDerivAt_diseqMap hπ h1 hY₀ hY₁).continuousAt.comp_of_eq continuousAt_fst rfl
  have hF : ContinuousAt (fun q : W × ℝ => femaleVar (WithLp.ofLp (WithLp.ofLp q.1).1) q.2)
      (theta π pY, lam) :=
    (continuousAt_femaleVar hπ hl₀).comp_of_eq
      (by fun_prop : Continuous fun q : W × ℝ =>
        (WithLp.ofLp (WithLp.ofLp q.1).1, q.2)).continuousAt
      rfl
  have hS : ContinuousAt (fun q : W × ℝ =>
      sexVar (WithLp.ofLp (WithLp.ofLp q.1).1) (WithLp.ofLp q.1).2 q.2) (theta π pY, lam) :=
    (continuousAt_sexVar hπ h1 hY₀ hY₁ hl₀ hl₁).comp_of_eq
      (by fun_prop : Continuous fun q : W × ℝ =>
        ((WithLp.ofLp (WithLp.ofLp q.1).1, (WithLp.ofLp q.1).2), q.2)).continuousAt rfl
  have hden : (diseqMap (theta π pY)).1 ^ 2 + (diseqMap (theta π pY)).2 ^ 2 ≠ 0 := by
    have hsq : diseqDist π pY ^ 2 = (diseqMap (theta π pY)).1 ^ 2 +
        (diseqMap (theta π pY)).2 ^ 2 := by
      rw [diseqDist, Real.sq_sqrt (by positivity)]
      rfl
    rw [← hsq]
    positivity
  have h1' : ContinuousAt (fun q : W × ℝ => (diseqMap q.1).1) (theta π pY, lam) :=
    continuous_fst.continuousAt.comp_of_eq hD rfl
  have h2' : ContinuousAt (fun q : W × ℝ => (diseqMap q.1).2) (theta π pY, lam) :=
    continuous_snd.continuousAt.comp_of_eq hD rfl
  have hin : ContinuousAt (fun q : W × ℝ => ((diseqMap q.1).1 ^ 2 *
      femaleVar (WithLp.ofLp (WithLp.ofLp q.1).1) q.2 + (diseqMap q.1).2 ^ 2 *
      sexVar (WithLp.ofLp (WithLp.ofLp q.1).1) (WithLp.ofLp q.1).2 q.2) /
      ((diseqMap q.1).1 ^ 2 + (diseqMap q.1).2 ^ 2)) (theta π pY, lam) :=
    (((h1'.pow 2).mul hF).add ((h2'.pow 2).mul hS)).div ((h1'.pow 2).add (h2'.pow 2)) hden
  exact Real.continuous_sqrt.continuousAt.comp_of_eq hin rfl

private theorem distVar_pos {pY lam : ℝ} (hπ : ∀ j, 0 < π j) (h1 : ∑ j, π j = 1)
    (hY₀ : 0 < pY) (hY₁ : pY < 1) (hl₀ : 0 < lam) (hl₁ : lam < 1)
    (hΔ : 0 < diseqDist π pY) : 0 < distVar π pY lam := by
  have hF := femaleVar_pos hπ h1 hl₀
  have hS := sexVar_pos hπ h1 hY₀ hY₁ hl₀ hl₁
  have hsq : diseqDist π pY ^ 2 = femaleDiseq π ^ 2 + sexDiseq π pY ^ 2 := by
    rw [diseqDist, Real.sq_sqrt (by positivity)]
  have hden : 0 < femaleDiseq π ^ 2 + sexDiseq π pY ^ 2 := by
    rw [← hsq]
    positivity
  rw [distVar]
  refine div_pos ?_ hden
  rcases (sq_nonneg (femaleDiseq π)).lt_or_eq with hf | hf
  · nlinarith [sq_nonneg (sexDiseq π pY)]
  · have hm : 0 < sexDiseq π pY ^ 2 := by linarith
    nlinarith [sq_nonneg (femaleDiseq π)]

private theorem gaussian_Iio_neg (z : ℝ) :
    (gaussianReal 0 1).real (Set.Iio (-z)) = 1 - cdf (gaussianReal 0 1) z := by
  have hsym : (gaussianReal 0 1).real (Set.Iio (-z)) = (gaussianReal 0 1).real (Set.Ioi z) := by
    have hneg := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at hneg
    conv_lhs => rw [← hneg]
    rw [map_measureReal_apply measurable_neg measurableSet_Iio]
    congr 1
    ext x
    simp
  rw [hsym, ← Set.compl_Iic, measureReal_compl measurableSet_Iic, ← cdf_eq_real]
  simp

private theorem gaussian_cdf_neg (z : ℝ) :
    cdf (gaussianReal 0 1) (-z) = 1 - cdf (gaussianReal 0 1) z := by
  have hns : NullSingletonClass (gaussianReal 0 (1 : ℝ≥0)) :=
    nullSingletonClass_gaussianReal (by norm_num)
  rw [cdf_eq_real, ← gaussian_Iio_neg, measureReal_def, measureReal_def,
    measure_congr Iio_ae_eq_Iic.symm]

/-- The lower tail of the limit law of the centred upper confidence bound. -/
private theorem gaussian_tail {v z α : ℝ} (hv : 0 < v) (hz : cdf (gaussianReal 0 1) z = 1 - α) :
    (gaussianReal (0 + z * √v) v.toNNReal).real (Set.Iio 0) = α := by
  set τ := √v with hτ_def
  have hτ : 0 < τ := Real.sqrt_pos.2 hv
  have hmap : (gaussianReal 0 1).map (fun x => τ * x + (0 + z * τ)) =
      gaussianReal (0 + z * τ) v.toNNReal := by
    rw [show (fun x => τ * x + (0 + z * τ)) = (· + (0 + z * τ)) ∘ (τ * ·) from rfl,
      ← Measure.map_map (measurable_add_const _) (measurable_const_mul τ),
      gaussianReal_map_const_mul, gaussianReal_map_add_const, mul_zero, zero_add]
    congr 1
    ext
    simp only [mul_one, NNReal.coe_mk, Real.coe_toNNReal _ hv.le, hτ_def, Real.sq_sqrt hv.le]
  rw [← hmap, map_measureReal_apply (by fun_prop) measurableSet_Iio]
  have hpre : (fun x => τ * x + (0 + z * τ)) ⁻¹' Set.Iio 0 = Set.Iio (-z) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iio, zero_add]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  rw [hpre, gaussian_Iio_neg, hz]
  ring

/-- The upper confidence bound `Δ̂ + z τ̂ / √N` on the sampling space. -/
private noncomputable def ucb (z : ℝ) (n₁ n₂ : ℕ) (ω : (ℕ → Fin 3) × (ℕ → Bool)) : ℝ :=
  euclNorm (diseqMap (thetaHat n₁ n₂ ω)) +
    z * tauMap (thetaHat n₁ n₂ ω, (n₁ : ℝ) / (n₁ + n₂)) / √((n₁ : ℝ) + n₂)

private theorem measurable_ucb (z : ℝ) (n₁ n₂ : ℕ) : Measurable (ucb z n₁ n₂) :=
  measurable_comp_thetaHat (fun w => euclNorm (diseqMap w) +
    z * tauMap (w, (n₁ : ℝ) / (n₁ + n₂)) / √((n₁ : ℝ) + n₂)) n₁ n₂

/-- The standing hypotheses of the asymptotic statements. -/
private structure Setting (π : Fin 3 → ℝ) (pY : I) (n₁ n₂ : ℕ → ℕ) (lam : ℝ) : Prop where
  pos : ∀ j, 0 < π j
  sum : ∑ j, π j = 1
  pY_pos : 0 < (pY : ℝ)
  pY_lt : (pY : ℝ) < 1
  lam_pos : 0 < lam
  lam_lt : lam < 1
  size : Tendsto (fun k => n₁ k + n₂ k) atTop atTop
  ratio : Tendsto (fun k => (n₁ k : ℝ) / (n₁ k + n₂ k)) atTop (𝓝 lam)

private theorem Setting.sqrt_size {pY : I} {n₁ n₂ : ℕ → ℕ} {lam : ℝ}
    (hS : Setting π pY n₁ n₂ lam) : Tendsto (fun k => √((n₁ k : ℝ) + n₂ k)) atTop atTop := by
  have hNr : Tendsto (fun k => ((n₁ k : ℝ) + n₂ k)) atTop atTop := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hS.size
    refine this.congr fun k => ?_
    simp
  exact Real.tendsto_sqrt_atTop.comp hNr

/-- The consistency of the upper confidence bound. -/
private theorem tendstoInMeasure_ucb {pY : I} {n₁ n₂ : ℕ → ℕ} {lam : ℝ}
    (hS : Setting π pY n₁ n₂ lam) (hΔ : 0 < diseqDist π pY) (z : ℝ) :
    TendstoInMeasure (jointDraws (fun j => (hS.pos j).le) hS.sum pY)
        (fun k ω => tauMap (thetaHat (n₁ k) (n₂ k) ω, (n₁ k : ℝ) / (n₁ k + n₂ k))) atTop
        (fun _ => √(distVar π pY lam)) ∧
      TendstoInMeasure (jointDraws (fun j => (hS.pos j).le) hS.sum pY)
        (fun k => ucb z (n₁ k) (n₂ k)) atTop (fun _ => diseqDist π pY) := by
  have hR := tendstoInDistribution_thetaHat (fun j => (hS.pos j).le) hS.sum pY hS.lam_pos
    hS.lam_lt hS.size hS.ratio
  have hθ := tendstoInMeasure_of_scaled hR hS.sqrt_size
  have hT := (tendstoInMeasure_prodMk_seq hθ hS.ratio).comp_const_of_continuousAt
    (continuousAt_tauMap hS.pos hS.sum hS.pY_pos hS.pY_lt hS.lam_pos hS.lam_lt hΔ)
  have hD := hθ.comp_const_of_continuousAt (f := fun w => euclNorm (diseqMap w))
    (continuous_euclNorm.continuousAt.comp_of_eq
      (hasFDerivAt_diseqMap hS.pos hS.sum hS.pY_pos hS.pY_lt).continuousAt rfl)
  have hinv : Tendsto (fun k => (√((n₁ k : ℝ) + n₂ k))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hS.sqrt_size
  have hpair := (tendstoInMeasure_prodMk hD (tendstoInMeasure_prodMk_seq hT hinv))
  have hU := hpair.comp_const_of_continuousAt (f := fun q : ℝ × (ℝ × ℝ) => q.1 + z * q.2.1 * q.2.2)
    (by fun_prop)
  refine ⟨hT, ?_⟩
  refine hU.congr' (Eventually.of_forall fun k => ae_of_all _ fun ω => ?_) ?_
  · simp only [ucb, div_eq_mul_inv]
  · exact EventuallyEq.of_eq (by simp; rfl)

/-- Away from the margin, the rejection probability tends to `0` or to `1`. -/
private theorem tendsto_reject_of_ne {pY : I} {n₁ n₂ : ℕ → ℕ} {lam : ℝ}
    (hS : Setting π pY n₁ n₂ lam) (hΔ : 0 < diseqDist π pY) (ε z : ℝ) :
    (ε < diseqDist π pY → Tendsto (fun k => (jointDraws (fun j => (hS.pos j).le) hS.sum pY).real
      {ω | ucb z (n₁ k) (n₂ k) ω < ε}) atTop (𝓝 0)) ∧
    (diseqDist π pY < ε → Tendsto (fun k => (jointDraws (fun j => (hS.pos j).le) hS.sum pY).real
      {ω | ucb z (n₁ k) (n₂ k) ω < ε}) atTop (𝓝 1)) := by
  set P := jointDraws (fun j => (hS.pos j).le) hS.sum pY
  have hU := (tendstoInMeasure_ucb hS hΔ z).2
  rw [tendstoInMeasure_iff_dist] at hU
  have hreal : ∀ δ, 0 < δ → Tendsto (fun k => P.real {ω | δ ≤ dist (ucb z (n₁ k) (n₂ k) ω)
      (diseqDist π pY)}) atTop (𝓝 0) := fun δ hδ => by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hU δ hδ)
    exact this
  constructor
  · intro hlt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hreal (diseqDist π pY - ε) (by linarith)) (fun _ => measureReal_nonneg) fun k => ?_
    refine measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  · intro hlt
    have hc : Tendsto (fun k => P.real {ω | ucb z (n₁ k) (n₂ k) ω < ε}ᶜ) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hreal (ε - diseqDist π pY) (by linarith)) (fun _ => measureReal_nonneg) fun k => ?_
      refine measureReal_mono (fun ω hω => ?_)
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω ⊢
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    have heq : ∀ k, P.real {ω | ucb z (n₁ k) (n₂ k) ω < ε} =
        1 - P.real {ω | ucb z (n₁ k) (n₂ k) ω < ε}ᶜ := fun k => by
      rw [measureReal_compl (measurableSet_lt (measurable_ucb z _ _) measurable_const)]
      simp
    simp_rw [heq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hc

/-- At the margin, the rejection probability tends to the nominal level. -/
private theorem tendsto_reject_of_eq {pY : I} {n₁ n₂ : ℕ → ℕ} {lam : ℝ}
    (hS : Setting π pY n₁ n₂ lam) {ε z α : ℝ} (hΔ : diseqDist π pY = ε) (hε : 0 < ε)
    (hz : cdf (gaussianReal 0 1) z = 1 - α) :
    Tendsto (fun k => (jointDraws (fun j => (hS.pos j).le) hS.sum pY).real
      {ω | ucb z (n₁ k) (n₂ k) ω < ε}) atTop (𝓝 α) := by
  set P := jointDraws (fun j => (hS.pos j).le) hS.sum pY
  have hΔ' : 0 < diseqDist π pY := hΔ ▸ hε
  set v := distVar π pY lam with hv_def
  have hv : 0 < v := distVar_pos hS.pos hS.sum hS.pY_pos hS.pY_lt hS.lam_pos hS.lam_lt hΔ'
  have hP2 := tendstoInDistribution_euclNorm hS.pos hS.sum hS.pY_pos hS.pY_lt hS.lam_pos
    hS.lam_lt hS.size hS.ratio hΔ'
  have hT := (tendstoInMeasure_ucb hS hΔ' z).1
  have hY := hT.comp_const_of_continuousAt (f := fun x => z * x) (by fun_prop)
  have hYm : ∀ k, AEMeasurable (fun ω => z * tauMap (thetaHat (n₁ k) (n₂ k) ω,
      (n₁ k : ℝ) / (n₁ k + n₂ k))) P := fun k =>
    (measurable_comp_thetaHat (fun w => z * tauMap (w, (n₁ k : ℝ) / (n₁ k + n₂ k))) _
      _).aemeasurable
  have hW := hP2.add_of_tendstoInMeasure_const hY hYm
  have hlim : (gaussianReal 0 v.toNNReal).map (fun ω => id ω + z * √v) =
      gaussianReal (0 + z * √v) v.toNNReal := gaussianReal_map_add_const _
  have hns : NullSingletonClass (gaussianReal (0 + z * √v) v.toNNReal) :=
    nullSingletonClass_gaussianReal (by simpa using hv)
  have hnull : ((⟨(gaussianReal 0 v.toNNReal).map (fun ω => id ω + z * √v), inferInstance⟩ :
      ProbabilityMeasure ℝ) : Measure ℝ) (frontier (Set.Iio 0)) = 0 := by
    change ((gaussianReal 0 v.toNNReal).map (fun ω => id ω + z * √v)) (frontier (Set.Iio 0)) = 0
    rw [hlim, frontier_Iio]
    exact measure_singleton 0
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hW.tendsto hnull
  have hport' : Tendsto (fun k => (P.map (fun ω => √((n₁ k : ℝ) + n₂ k) •
      (euclNorm (diseqMap (thetaHat (n₁ k) (n₂ k) ω)) - euclNorm (diseqMap (theta π pY))) +
      z * tauMap (thetaHat (n₁ k) (n₂ k) ω, (n₁ k : ℝ) / (n₁ k + n₂ k)))) (Set.Iio 0)) atTop
      (𝓝 (((gaussianReal 0 v.toNNReal).map (fun ω => id ω + z * √v)) (Set.Iio 0))) := hport
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hport'
  have hval : (((gaussianReal 0 v.toNNReal).map (fun ω => id ω + z * √v)) (Set.Iio 0)).toReal =
      α := by
    rw [← measureReal_def, hlim]
    exact gaussian_tail hv hz
  rw [hval] at hreal
  refine hreal.congr' ?_
  filter_upwards [hS.sqrt_size.eventually_gt_atTop 0] with k hk
  set c := √((n₁ k : ℝ) + n₂ k) with hc_def
  set l := (n₁ k : ℝ) / (n₁ k + n₂ k)
  have hWm : Measurable (fun ω => c • (euclNorm (diseqMap (thetaHat (n₁ k) (n₂ k) ω)) -
      euclNorm (diseqMap (theta π pY))) + z * tauMap (thetaHat (n₁ k) (n₂ k) ω, l)) :=
    measurable_comp_thetaHat (fun w => c • (euclNorm (diseqMap w) -
      euclNorm (diseqMap (theta π pY))) + z * tauMap (w, l)) _ _
  have hset : {ω | ucb z (n₁ k) (n₂ k) ω < ε} = (fun ω => c • (euclNorm (diseqMap
      (thetaHat (n₁ k) (n₂ k) ω)) - euclNorm (diseqMap (theta π pY))) +
      z * tauMap (thetaHat (n₁ k) (n₂ k) ω, l)) ⁻¹' Set.Iio 0 := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, ucb, smul_eq_mul]
    rw [show euclNorm (diseqMap (theta π pY)) = ε from hΔ]
    set D := euclNorm (diseqMap (thetaHat (n₁ k) (n₂ k) ω))
    set T := tauMap (thetaHat (n₁ k) (n₂ k) ω, l)
    have e : c * (D + z * T / c - ε) = c * (D - ε) + z * T := by
      field_simp
      ring
    constructor
    · intro h
      have := mul_lt_mul_of_pos_left (sub_neg.2 h) hk
      rw [mul_zero, e] at this
      exact this
    · intro h
      by_contra hc'
      push Not at hc'
      have := mul_nonneg hk.le (sub_nonneg.2 hc')
      linarith
  simp only [Function.comp_apply]
  rw [hset, Measure.map_apply hWm measurableSet_Iio, measureReal_def]

/-- The rejection probability is asymptotically `Φ(√N (ε - Δ) / τ - z)`. -/
private theorem tendsto_reject_sub_cdf {pY : I} {n₁ n₂ : ℕ → ℕ} {lam : ℝ}
    (hS : Setting π pY n₁ n₂ lam) (hΔ : 0 < diseqDist π pY) (ε z : ℝ) :
    Tendsto (fun k => (jointDraws (fun j => (hS.pos j).le) hS.sum pY).real
      {ω | ucb z (n₁ k) (n₂ k) ω < ε} - cdf (gaussianReal 0 1)
        (√((n₁ k : ℝ) + n₂ k) * (ε - diseqDist π pY) / √(distVar π pY lam) - z)) atTop
      (𝓝 0) := by
  have hτ : 0 < √(distVar π pY lam) := Real.sqrt_pos.2
    (distVar_pos hS.pos hS.sum hS.pY_pos hS.pY_lt hS.lam_pos hS.lam_lt hΔ)
  rcases lt_trichotomy (diseqDist π pY) ε with h | h | h
  · have hP := (tendsto_reject_of_ne hS hΔ ε z).2 h
    have harg : Tendsto (fun k => √((n₁ k : ℝ) + n₂ k) * (ε - diseqDist π pY) /
        √(distVar π pY lam) - z) atTop atTop := by
      have := tendsto_atTop_add_const_right _ (-z)
        (hS.sqrt_size.atTop_mul_const (div_pos (sub_pos.2 h) hτ))
      refine this.congr fun k => ?_
      ring
    simpa using hP.sub ((tendsto_cdf_atTop (μ := gaussianReal 0 1)).comp harg)
  · have hP := tendsto_reject_of_eq hS (α := 1 - cdf (gaussianReal 0 1) z) h (h ▸ hΔ)
      (by ring)
    have harg : ∀ k, √((n₁ k : ℝ) + n₂ k) * (ε - diseqDist π pY) /
        √(distVar π pY lam) - z = -z := fun k => by
      rw [h]
      simp
    simp_rw [harg, gaussian_cdf_neg]
    simpa using hP.sub_const (1 - cdf (gaussianReal 0 1) z)
  · have hP := (tendsto_reject_of_ne hS hΔ ε z).1 h
    have harg : Tendsto (fun k => √((n₁ k : ℝ) + n₂ k) * (ε - diseqDist π pY) /
        √(distVar π pY lam) - z) atTop atBot := by
      have := tendsto_atBot_add_const_right _ (-z)
        (hS.sqrt_size.atTop_mul_const_of_neg (div_neg_of_neg_of_pos (sub_neg.2 h) hτ))
      refine this.congr fun k => ?_
      ring
    simpa using hP.sub ((tendsto_cdf_atBot (μ := gaussianReal 0 1)).comp harg)

end Test

/-! ### The asymptotic statements -/

/-- **The sampling law.** The joint law of the female genotype counts `x` of a sample of `n₁`
females and the number `y` of `A` alleles in a sample of `n₂` males, drawn independently: the
multinomial law `Mult(n₁; π)` of `x` times the binomial law `Bin(n₂, pY)` of `y`.

Source: S. Wellek and A. Ziegler, *Testing for goodness rather than lack of fit of an X-chromosomal
SNP to the Hardy-Weinberg model*, PLoS ONE 14(2) (2019) e0212344, Materials and methods, after
Eq. (10): `(X₁, X₂, X₃)` and `Y` belong to independent samples of sizes `n₁` and `n₂` from a
multinomial distribution with parameters `(π₁, π₂, π₃)` and a binomial distribution with parameter
`p_Y`. -/
noncomputable def sampleLaw (n₁ n₂ : ℕ) (π : Fin 3 → ℝ) (h0 : ∀ j, 0 ≤ π j)
    (h1 : ∑ j, π j = 1) (pY : I) : Measure ((Fin 3 → ℕ) × ℕ) :=
  (multinomial n₁ π h0 h1).toMeasure.prod Bin(n₂, pY)

instance (n₁ n₂ : ℕ) (π : Fin 3 → ℝ) (h0 : ∀ j, 0 ≤ π j) (h1 : ∑ j, π j = 1) (pY : I) :
    IsProbabilityMeasure (sampleLaw n₁ n₂ π h0 h1 pY) := by
  unfold sampleLaw
  infer_instance

section Public

variable {π : Fin 3 → ℝ}

private theorem measurable_counts (n₁ n₂ : ℕ) :
    Measurable fun ω : (ℕ → Fin 3) × (ℕ → Bool) => (fcount n₁ ω.1, mcount n₂ ω.2) :=
  ((measurable_fcount n₁).comp measurable_fst).prodMk ((measurable_mcount n₂).comp measurable_snd)

private theorem map_counts (h0 : ∀ j, 0 ≤ π j) (h1 : ∑ j, π j = 1) (pY : I) (n₁ n₂ : ℕ) :
    (jointDraws h0 h1 pY).map (fun ω => (fcount n₁ ω.1, mcount n₂ ω.2)) =
      sampleLaw n₁ n₂ π h0 h1 pY := by
  rw [sampleLaw, ← map_fcount h0 h1 n₁, ← map_mcount pY n₂,
    Measure.map_prod_map _ _ (measurable_fcount n₁) (measurable_mcount n₂)]
  rfl

private theorem sampleLaw_real_rejects (h0 : ∀ j, 0 ≤ π j) (h1 : ∑ j, π j = 1) (pY : I)
    (ε z : ℝ) (n₁ n₂ : ℕ) :
    (sampleLaw n₁ n₂ π h0 h1 pY).real {x | Rejects ε z n₁ n₂ x.1 x.2} =
      (jointDraws h0 h1 pY).real {ω | ucb z n₁ n₂ ω < ε} := by
  rw [← map_counts h0 h1 pY n₁ n₂, map_measureReal_apply (measurable_counts n₁ n₂)
    (Set.to_countable _).measurableSet]
  rfl

/-- **Proposition 1: joint asymptotic normality of the two components.** Let the female genotype
probabilities `π` be positive with sum `1`, let `0 < pY < 1`, and let the sample sizes `n₁ k` and
`n₂ k` satisfy `N = n₁ k + n₂ k → ∞` and `n₁ k / N → lam ∈ (0, 1)`. Under the sampling laws
`sampleLaw (n₁ k) (n₂ k) π pY`, `√N (Δ̂_f^± - Δ_f^±, Δ̂_m^± - Δ_m^±)` converges in distribution to a
pair of independent centred normal variables with variances `σ_f² = femaleVar π lam` and
`σ_m² = sexVar π pY lam`, where `Δ̂_f^±` and `Δ̂_m^±` are the components at the relative frequencies
`freqHat` and `freqYHat`.

Source: S. Wellek and A. Ziegler, *Testing for goodness rather than lack of fit of an X-chromosomal
SNP to the Hardy-Weinberg model*, PLoS ONE 14(2) (2019) e0212344, Materials and methods,
Proposition 1 and Eqs. (12)–(14), with `σ_m²` as in `sexVar`; the proof is derived here, from the
central limit theorems of the two samples and the delta method (the source gives its proof in its
S1 Appendix). -/
theorem tendstoInDistribution_diseqHat (hπ : ∀ j, 0 < π j) (h1 : ∑ j, π j = 1) {pY : I}
    (hY₀ : 0 < (pY : ℝ)) (hY₁ : (pY : ℝ) < 1) {lam : ℝ} (hl₀ : 0 < lam) (hl₁ : lam < 1)
    {n₁ n₂ : ℕ → ℕ} (hN : Tendsto (fun k => n₁ k + n₂ k) atTop atTop)
    (hlam : Tendsto (fun k => (n₁ k : ℝ) / (n₁ k + n₂ k)) atTop (𝓝 lam)) :
    TendstoInDistribution (fun k (x : (Fin 3 → ℕ) × ℕ) =>
        (√((n₁ k : ℝ) + n₂ k) * (femaleDiseq (freqHat (n₁ k) x.1) - femaleDiseq π),
          √((n₁ k : ℝ) + n₂ k) *
            (sexDiseq (freqHat (n₁ k) x.1) (freqYHat (n₂ k) x.2) - sexDiseq π pY))) atTop id
      (fun k => sampleLaw (n₁ k) (n₂ k) π (fun j => (hπ j).le) h1 pY)
      ((gaussianReal 0 (femaleVar π lam).toNNReal).prod
        (gaussianReal 0 (sexVar π pY lam).toNNReal)) :=
  tendstoInDistribution_of_map_eq (fun k => measurable_counts (n₁ k) (n₂ k))
    (fun k => map_counts (fun j => (hπ j).le) h1 pY (n₁ k) (n₂ k))
    (fun _ => measurable_of_countable _)
    (tendstoInDistribution_diseqMap hπ h1 hY₀ hY₁ hl₀ hl₁ hN hlam)

/-- **Proposition 2: asymptotic normality of the distance.** Let the female genotype probabilities
`π` be positive with sum `1`, let `0 < pY < 1`, and let the sample sizes `n₁ k` and `n₂ k` satisfy
`N = n₁ k + n₂ k → ∞` and `n₁ k / N → lam ∈ (0, 1)`. If `Δ = diseqDist π pY > 0`, then under the
sampling laws `√N (Δ̂ - Δ)` converges in distribution to a centred normal variable with variance
`τ² = distVar π pY lam`, where `Δ̂ = distHat`.

Source: S. Wellek and A. Ziegler, *Testing for goodness rather than lack of fit of an X-chromosomal
SNP to the Hardy-Weinberg model*, PLoS ONE 14(2) (2019) e0212344, Materials and methods,
Proposition 2 and Eq. (15), stated there when `Δ_f^±` or `Δ_m^±` does not vanish; the proof is
derived here, by the delta method from Proposition 1, as the source indicates. -/
theorem tendstoInDistribution_distHat (hπ : ∀ j, 0 < π j) (h1 : ∑ j, π j = 1) {pY : I}
    (hY₀ : 0 < (pY : ℝ)) (hY₁ : (pY : ℝ) < 1) {lam : ℝ} (hl₀ : 0 < lam) (hl₁ : lam < 1)
    {n₁ n₂ : ℕ → ℕ} (hN : Tendsto (fun k => n₁ k + n₂ k) atTop atTop)
    (hlam : Tendsto (fun k => (n₁ k : ℝ) / (n₁ k + n₂ k)) atTop (𝓝 lam))
    (hΔ : 0 < diseqDist π pY) :
    TendstoInDistribution (fun k (x : (Fin 3 → ℕ) × ℕ) =>
        √((n₁ k : ℝ) + n₂ k) * (distHat (n₁ k) (n₂ k) x.1 x.2 - diseqDist π pY)) atTop id
      (fun k => sampleLaw (n₁ k) (n₂ k) π (fun j => (hπ j).le) h1 pY)
      (gaussianReal 0 (distVar π pY lam).toNNReal) :=
  tendstoInDistribution_of_map_eq (fun k => measurable_counts (n₁ k) (n₂ k))
    (fun k => map_counts (fun j => (hπ j).le) h1 pY (n₁ k) (n₂ k))
    (fun _ => measurable_of_countable _)
    (tendstoInDistribution_euclNorm hπ h1 hY₀ hY₁ hl₀ hl₁ hN hlam hΔ)

/-- **The test attains the nominal level at the margin.** Let the female genotype probabilities `π`
be positive with sum `1`, let `0 < pY < 1`, and let the sample sizes `n₁ k` and `n₂ k` satisfy
`N = n₁ k + n₂ k → ∞` and `n₁ k / N → lam ∈ (0, 1)`. Let `ε > 0`, let `z` satisfy `Φ(z) = 1 - α`,
with `Φ` the standard normal distribution function, and let `Δ = ε`. Then under the sampling laws
the probability that the test `Rejects ε z` rejects tends to `α`.

Source: S. Wellek and A. Ziegler, *Testing for goodness rather than lack of fit of an X-chromosomal
SNP to the Hardy-Weinberg model*, PLoS ONE 14(2) (2019) e0212344, Materials and methods,
Eqs. (16)–(19): the critical region (19) of the test at asymptotic level `α` for the problem (17),
with `z = z_{1-α}`; the limit and its proof are derived here. -/
theorem tendsto_rejects_of_eq_margin (hπ : ∀ j, 0 < π j) (h1 : ∑ j, π j = 1) {pY : I}
    (hY₀ : 0 < (pY : ℝ)) (hY₁ : (pY : ℝ) < 1) {lam : ℝ} (hl₀ : 0 < lam) (hl₁ : lam < 1)
    {n₁ n₂ : ℕ → ℕ} (hN : Tendsto (fun k => n₁ k + n₂ k) atTop atTop)
    (hlam : Tendsto (fun k => (n₁ k : ℝ) / (n₁ k + n₂ k)) atTop (𝓝 lam)) {ε z α : ℝ}
    (hε : 0 < ε) (hz : cdf (gaussianReal 0 1) z = 1 - α) (hΔ : diseqDist π pY = ε) :
    Tendsto (fun k => (sampleLaw (n₁ k) (n₂ k) π (fun j => (hπ j).le) h1 pY).real
      {x | Rejects ε z (n₁ k) (n₂ k) x.1 x.2}) atTop (𝓝 α) := by
  have hS : Setting π pY n₁ n₂ lam := ⟨hπ, h1, hY₀, hY₁, hl₀, hl₁, hN, hlam⟩
  simp_rw [sampleLaw_real_rejects]
  exact tendsto_reject_of_eq hS hΔ hε hz

/-- **Inside the null hypothesis the rejection probability vanishes.** Let the female genotype
probabilities `π` be positive with sum `1`, let `0 < pY < 1`, and let the sample sizes `n₁ k` and
`n₂ k` satisfy `N = n₁ k + n₂ k → ∞` and `n₁ k / N → lam ∈ (0, 1)`. If `0 < ε < Δ`, then for every
`z`, under the sampling laws the probability that the test `Rejects ε z` rejects tends to `0`.

Source: S. Wellek and A. Ziegler, *Testing for goodness rather than lack of fit of an X-chromosomal
SNP to the Hardy-Weinberg model*, PLoS ONE 14(2) (2019) e0212344, Materials and methods,
Eqs. (16)–(19): the test with critical region (19) has asymptotic level `α`; the limit and its proof
are derived here. -/
theorem tendsto_rejects_of_margin_lt (hπ : ∀ j, 0 < π j) (h1 : ∑ j, π j = 1) {pY : I}
    (hY₀ : 0 < (pY : ℝ)) (hY₁ : (pY : ℝ) < 1) {lam : ℝ} (hl₀ : 0 < lam) (hl₁ : lam < 1)
    {n₁ n₂ : ℕ → ℕ} (hN : Tendsto (fun k => n₁ k + n₂ k) atTop atTop)
    (hlam : Tendsto (fun k => (n₁ k : ℝ) / (n₁ k + n₂ k)) atTop (𝓝 lam)) {ε : ℝ}
    (hε : 0 < ε) (hΔ : ε < diseqDist π pY) (z : ℝ) :
    Tendsto (fun k => (sampleLaw (n₁ k) (n₂ k) π (fun j => (hπ j).le) h1 pY).real
      {x | Rejects ε z (n₁ k) (n₂ k) x.1 x.2}) atTop (𝓝 0) := by
  have hS : Setting π pY n₁ n₂ lam := ⟨hπ, h1, hY₀, hY₁, hl₀, hl₁, hN, hlam⟩
  simp_rw [sampleLaw_real_rejects]
  exact (tendsto_reject_of_ne hS (hε.trans hΔ) ε z).1 hΔ

/-- **The test has asymptotic level `α`.** Let the female genotype probabilities `π` be positive
with sum `1`, let `0 < pY < 1`, and let the sample sizes `n₁ k` and `n₂ k` satisfy
`N = n₁ k + n₂ k → ∞` and `n₁ k / N → lam ∈ (0, 1)`. Let `ε > 0` and let `z` satisfy `Φ(z) = 1 - α`,
with `Φ` the standard normal distribution function. If `Δ ≥ ε`, then for every `δ > 0`, under the
sampling laws the probability that the test `Rejects ε z` rejects is eventually at most `α + δ`.

Source: S. Wellek and A. Ziegler, *Testing for goodness rather than lack of fit of an X-chromosomal
SNP to the Hardy-Weinberg model*, PLoS ONE 14(2) (2019) e0212344, Materials and methods,
Eqs. (16)–(19): the critical region (19) of the test at asymptotic level `α` for the problem (17),
with `z = z_{1-α}`; the bound and its proof are derived here. -/
theorem eventually_rejects_le (hπ : ∀ j, 0 < π j) (h1 : ∑ j, π j = 1) {pY : I}
    (hY₀ : 0 < (pY : ℝ)) (hY₁ : (pY : ℝ) < 1) {lam : ℝ} (hl₀ : 0 < lam) (hl₁ : lam < 1)
    {n₁ n₂ : ℕ → ℕ} (hN : Tendsto (fun k => n₁ k + n₂ k) atTop atTop)
    (hlam : Tendsto (fun k => (n₁ k : ℝ) / (n₁ k + n₂ k)) atTop (𝓝 lam)) {ε z α : ℝ}
    (hε : 0 < ε) (hz : cdf (gaussianReal 0 1) z = 1 - α) (hnull : EquivNull ε π pY)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, (sampleLaw (n₁ k) (n₂ k) π (fun j => (hπ j).le) h1 pY).real
      {x | Rejects ε z (n₁ k) (n₂ k) x.1 x.2} ≤ α + δ := by
  have hα : 0 ≤ α := by
    have := cdf_le_one (μ := gaussianReal 0 1) z
    linarith
  rcases (show ε ≤ diseqDist π pY from hnull).lt_or_eq with h | h
  · exact (tendsto_rejects_of_margin_lt hπ h1 hY₀ hY₁ hl₀ hl₁ hN hlam hε h z).eventually
      (ge_mem_nhds (by linarith))
  · exact (tendsto_rejects_of_eq_margin hπ h1 hY₀ hY₁ hl₀ hl₁ hN hlam hε hz h.symm).eventually
      (ge_mem_nhds (by linarith))

/-- **The test is consistent.** Let the female genotype probabilities `π` be positive with sum `1`,
let `0 < pY < 1`, and let the sample sizes `n₁ k` and `n₂ k` satisfy `N = n₁ k + n₂ k → ∞` and
`n₁ k / N → lam ∈ (0, 1)`. If `0 < Δ < ε`, then for every `z`, under the sampling laws the
probability that the test `Rejects ε z` rejects tends to `1`.

Source: S. Wellek and A. Ziegler, *Testing for goodness rather than lack of fit of an X-chromosomal
SNP to the Hardy-Weinberg model*, PLoS ONE 14(2) (2019) e0212344, Materials and methods, "Planning a
study under a non-null alternative": the rejection probability of the test with critical region (19)
under a parameter with `Δ > 0`; the limit and its proof are derived here. -/
theorem tendsto_rejects_of_lt_margin (hπ : ∀ j, 0 < π j) (h1 : ∑ j, π j = 1) {pY : I}
    (hY₀ : 0 < (pY : ℝ)) (hY₁ : (pY : ℝ) < 1) {lam : ℝ} (hl₀ : 0 < lam) (hl₁ : lam < 1)
    {n₁ n₂ : ℕ → ℕ} (hN : Tendsto (fun k => n₁ k + n₂ k) atTop atTop)
    (hlam : Tendsto (fun k => (n₁ k : ℝ) / (n₁ k + n₂ k)) atTop (𝓝 lam)) {ε : ℝ}
    (hΔ₀ : 0 < diseqDist π pY) (hΔ : diseqDist π pY < ε) (z : ℝ) :
    Tendsto (fun k => (sampleLaw (n₁ k) (n₂ k) π (fun j => (hπ j).le) h1 pY).real
      {x | Rejects ε z (n₁ k) (n₂ k) x.1 x.2}) atTop (𝓝 1) := by
  have hS : Setting π pY n₁ n₂ lam := ⟨hπ, h1, hY₀, hY₁, hl₀, hl₁, hN, hlam⟩
  simp_rw [sampleLaw_real_rejects]
  exact (tendsto_reject_of_ne hS hΔ₀ ε z).2 hΔ

/-- **The rejection probability is asymptotically `Φ(√N (ε - Δ) / τ - z)`.** Let the female genotype
probabilities `π` be positive with sum `1`, let `0 < pY < 1`, and let the sample sizes `n₁ k` and
`n₂ k` satisfy `N = n₁ k + n₂ k → ∞` and `n₁ k / N → lam ∈ (0, 1)`. If `Δ > 0`, then for every `ε`
and every `z`, under the sampling laws the probability that the test `Rejects ε z` rejects minus
`Φ(√N (ε - Δ) / τ - z)` tends to `0`, where `Φ` is the standard normal distribution function and
`τ = √(distVar π pY lam)`.

Source: S. Wellek and A. Ziegler, *Testing for goodness rather than lack of fit of an X-chromosomal
SNP to the Hardy-Weinberg model*, PLoS ONE 14(2) (2019) e0212344, Materials and methods, "Planning a
study under a non-null alternative": the rejection probability of the test with critical region (19)
under a parameter with `Δ > 0` converges to `Φ[z_α - √N (Δ - ε)/τ_λ]` as `N → ∞` and `n₁/N → λ`; the
statement as a difference tending to `0` and its proof are derived here. -/
theorem tendsto_rejects_sub_cdf (hπ : ∀ j, 0 < π j) (h1 : ∑ j, π j = 1) {pY : I}
    (hY₀ : 0 < (pY : ℝ)) (hY₁ : (pY : ℝ) < 1) {lam : ℝ} (hl₀ : 0 < lam) (hl₁ : lam < 1)
    {n₁ n₂ : ℕ → ℕ} (hN : Tendsto (fun k => n₁ k + n₂ k) atTop atTop)
    (hlam : Tendsto (fun k => (n₁ k : ℝ) / (n₁ k + n₂ k)) atTop (𝓝 lam))
    (hΔ : 0 < diseqDist π pY) (ε z : ℝ) :
    Tendsto (fun k => (sampleLaw (n₁ k) (n₂ k) π (fun j => (hπ j).le) h1 pY).real
      {x | Rejects ε z (n₁ k) (n₂ k) x.1 x.2} - cdf (gaussianReal 0 1)
        (√((n₁ k : ℝ) + n₂ k) * (ε - diseqDist π pY) / √(distVar π pY lam) - z)) atTop
      (𝓝 0) := by
  have hS : Setting π pY n₁ n₂ lam := ⟨hπ, h1, hY₀, hY₁, hl₀, hl₁, hN, hlam⟩
  simp_rw [sampleLaw_real_rejects]
  exact tendsto_reject_sub_cdf hS hΔ ε z

end Public

end Domains.Biology.PopulationGenetics.XChromosomalHWEAsymptotics
