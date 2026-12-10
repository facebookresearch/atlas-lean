/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.GREMLREML
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Heritability explained by local ancestry in a two-way admixed population

`WantedExt.Biology.LocalAncestryHeritabilityWanted.ancestryDosage` and
`WantedExt.Biology.LocalAncestryHeritabilityWanted.genotypeDosage` describe diploid ancestry
and allele counts. `WantedExt.Biology.LocalAncestryHeritabilityWanted.standardizedGenotype`
and `WantedExt.Biology.LocalAncestryHeritabilityWanted.phenotype` define the standardized
additive model. `WantedExt.Biology.LocalAncestryHeritabilityWanted.snpHeritability`,
`WantedExt.Biology.LocalAncestryHeritabilityWanted.ancestryHeritability`, and
`WantedExt.Biology.LocalAncestryHeritabilityWanted.causalDifferentiation` define its parameters.

## Main results

`WantedExt.Biology.LocalAncestryHeritabilityWanted.ancestryHeritability_eq` proves genotype
and ancestry means and variances for measurable global ancestry with interior mean and
interior ancestral allele frequencies. It assumes conditionally independent Bernoulli
haplotype ancestries, and four independent Bernoulli allele draws at each SNP independent
of global ancestry and the entire haplotype ancestry vector. Under almost-sure constant
global ancestry, square-integrable environmental noise independent of the joint genotype
and ancestry vectors, phenotype variance one, and zero covariance between distinct SNP
ancestries with nonzero effects, it proves the exact local-ancestry heritability identity.

The proof computes conditional ancestry moments, separates allele and ancestry moments,
conditions genotype on the entire dosage vector by the tower property, and expands a
weighted ancestry variance. The zero SNP-heritability case is handled separately.

## References

N. Zaitlen, B. Pasaniuc, S. Sankararaman et al., "Leveraging population admixture to
characterize the heritability of complex traits", Nature Genetics 46 (2014), Online Methods,
equations (1)–(15), https://doi.org/10.1038/ng.3139.
-/

@[expose] public section

namespace WantedExt.Biology.LocalAncestryHeritabilityWanted

open MeasureTheory ProbabilityTheory

/-- Diploid local ancestry: the number of maternal and paternal copies from population one.
The haplotype index `0` denotes maternal and `1` paternal ancestry. -/
def ancestryDosage {Ω : Type*} {N : ℕ} (A : Fin N → Fin 2 → Ω → Fin 2)
    (s : Fin N) (ω : Ω) : ℝ :=
  (A s 0 ω).val + (A s 1 ω).val

/-- Diploid genotype: each haplotype selects the allele draw of its ancestral population. -/
def genotypeDosage {Ω : Type*} {N : ℕ} (A : Fin N → Fin 2 → Ω → Fin 2)
    (Z : Fin N → Fin 2 → Fin 2 → Ω → Fin 2) (s : Fin N) (ω : Ω) : ℝ :=
  ∑ h : Fin 2, ((A s h ω).val * (Z s h 1 ω).val +
    (1 - (A s h ω).val) * (Z s h 0 ω).val)

/-- Genotype centered by its population mean and divided by its population standard deviation. -/
noncomputable def standardizedGenotype {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) (g : Fin N → Ω → ℝ) (s : Fin N) (ω : Ω) : ℝ :=
  (g s ω - ∫ u, g s u ∂μ) / Real.sqrt (variance (g s) μ)

/-- The additive phenotype `y = ∑ₛ βₛ ḡₛ + ε`: fixed per-SNP coefficients `βₛ` times the
standardized genotypes `ḡₛ` (`standardizedGenotype`: centered by the population mean and divided
by the population standard deviation under `μ`), plus environmental noise `ε`. -/
noncomputable def phenotype {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) (g : Fin N → Ω → ℝ) (β : Fin N → ℝ) (ε : Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ s, β s * standardizedGenotype μ g s ω) + ε ω

/-- SNP heritability parameter `h² = ∑ₛ βₛ²` of the standardized additive model: the sum of the
squared per-SNP coefficients. -/
def snpHeritability {N : ℕ} (β : Fin N → ℝ) : ℝ := ∑ s, β s ^ 2

/-- Heritability explained by local ancestry, `h_γ² = Var(E[y | γ₁, …, γ_N])`: the variance of the
conditional expectation of the phenotype `y` given the entire vector of local ancestry dosages.
It is not divided by `Var(y)`, so it is a share of phenotypic variance when `Var(y) = 1`. -/
noncomputable def ancestryHeritability {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) (γ : Fin N → Ω → ℝ) (y : Ω → ℝ) : ℝ :=
  variance (μ[y | MeasurableSpace.comap (fun ω s => γ s ω) inferInstance]) μ

/-- Causal-variant differentiation `F_STC = ∑ₛ (βₛ² / h²) (p_{s,1} − p_{s,0})² / Var(gₛ)`, with
`h² = ∑ₛ βₛ²` (`snpHeritability`): the squared ancestral allele-frequency difference over the
genotype variance, averaged over SNPs with weights `βₛ²/h²`. Division is total: when all effects
vanish this expression is zero and the ratio interpretation is unused. -/
noncomputable def causalDifferentiation {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) (g : Fin N → Ω → ℝ) (p : Fin N → Fin 2 → unitInterval)
    (β : Fin N → ℝ) : ℝ :=
  ∑ s, (β s ^ 2 / snpHeritability β) *
    (((p s 1 : ℝ) - (p s 0 : ℝ)) ^ 2 / variance (g s) μ)

private lemma finite_memLp {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [Finite S] [MeasurableSingletonClass S] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → S) (hX : Measurable X) (f : S → ℝ) : MemLp (fun ω => f (X ω)) 2 μ := by
  obtain ⟨C, hC⟩ := Finite.exists_le (fun x => ‖f x‖)
  exact MemLp.of_bound ((measurable_of_finite f).comp hX).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => hC (X ω))

private lemma ancestry_memLp {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : Fin N → Fin 2 → Ω → Fin 2)
    (hA : ∀ s h, Measurable (A s h)) (s : Fin N) : MemLp (ancestryDosage A s) 2 μ := by
  exact (finite_memLp μ (A s 0) (hA s 0) (fun a => (a.val : ℝ))).add
    (finite_memLp μ (A s 1) (hA s 1) (fun a => (a.val : ℝ)))

private lemma theta_memLp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Θ : Ω → unitInterval) (hΘ : Measurable Θ) :
    MemLp (fun ω => (Θ ω : ℝ)) 2 μ := by
  refine MemLp.of_bound (measurable_subtype_coe.comp hΘ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Θ ω).property.1]
  exact (Θ ω).property.2

private lemma ancestry_cond_moments {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Θ : Ω → unitInterval) (hΘ : Measurable Θ)
    (A : Fin N → Fin 2 → Ω → Fin 2) (hA : ∀ s h, Measurable (A s h)) (s : Fin N)
    (hlaw : ∀ᵐ q ∂μ.map Θ, condDistrib (fun ω => (A s 0 ω, A s 1 ω)) Θ μ q =
      (bernoulliMeasure (1 : Fin 2) 0 q).prod (bernoulliMeasure (1 : Fin 2) 0 q)) :
    μ[ancestryDosage A s | MeasurableSpace.comap Θ inferInstance] =ᵐ[μ]
        (fun ω => 2 * (Θ ω : ℝ)) ∧
    μ[fun ω => ancestryDosage A s ω ^ 2 | MeasurableSpace.comap Θ inferInstance] =ᵐ[μ]
        (fun ω => 2 * (Θ ω : ℝ) + 2 * (Θ ω : ℝ) ^ 2) := by
  let f : Fin 2 × Fin 2 → ℝ := fun a => (a.1.val : ℝ) + (a.2.val : ℝ)
  have hf : StronglyMeasurable f := (measurable_of_finite f).stronglyMeasurable
  have hfsq : StronglyMeasurable (fun a => f a ^ 2) := hf.pow 2
  have hpair := (hA s 0).prodMk (hA s 1)
  have hmem := ancestry_memLp μ A hA s
  have hfirst := condExp_ae_eq_integral_condDistrib hΘ hpair.aemeasurable hf
    (hmem.integrable (by norm_num))
  have hsecond := condExp_ae_eq_integral_condDistrib hΘ hpair.aemeasurable hfsq
    hmem.integrable_sq
  have hpoint := ae_of_ae_map hΘ.aemeasurable hlaw
  have heval (q : unitInterval) :
      (∫ a, f a ∂(bernoulliMeasure (1 : Fin 2) 0 q).prod
        (bernoulliMeasure (1 : Fin 2) 0 q)) = 2 * (q : ℝ) ∧
      (∫ a, f a ^ 2 ∂(bernoulliMeasure (1 : Fin 2) 0 q).prod
        (bernoulliMeasure (1 : Fin 2) 0 q)) = 2 * (q : ℝ) + 2 * (q : ℝ) ^ 2 := by
    have hi : Integrable f ((bernoulliMeasure (1 : Fin 2) 0 q).prod
        (bernoulliMeasure (1 : Fin 2) 0 q)) := (MemLp.of_discrete (p := 2)).integrable (by norm_num)
    have hisq : Integrable (fun a => f a ^ 2) ((bernoulliMeasure (1 : Fin 2) 0 q).prod
        (bernoulliMeasure (1 : Fin 2) 0 q)) := (MemLp.of_discrete (p := 2)).integrable (by norm_num)
    constructor
    · rw [integral_prod _ hi]
      simp only [integral_bernoulliMeasure, smul_eq_mul]
      simp [f]
      ring
    · rw [integral_prod _ hisq]
      simp only [integral_bernoulliMeasure, smul_eq_mul]
      simp [f]
      ring
  constructor
  · filter_upwards [hfirst, hpoint] with ω hω hl
    exact hω.trans (by rw [hl]; exact (heval (Θ ω)).1)
  · filter_upwards [hsecond, hpoint] with ω hω hl
    exact hω.trans (by rw [hl]; exact (heval (Θ ω)).2)

private lemma ancestry_moments {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Θ : Ω → unitInterval) (hΘ : Measurable Θ)
    (θ : ℝ) (hmean : (∫ ω, (Θ ω : ℝ) ∂μ) = θ)
    (A : Fin N → Fin 2 → Ω → Fin 2) (hA : ∀ s h, Measurable (A s h)) (s : Fin N)
    (hlaw : ∀ᵐ q ∂μ.map Θ, condDistrib (fun ω => (A s 0 ω, A s 1 ω)) Θ μ q =
      (bernoulliMeasure (1 : Fin 2) 0 q).prod (bernoulliMeasure (1 : Fin 2) 0 q)) :
    (∫ ω, ancestryDosage A s ω ∂μ) = 2 * θ ∧
    variance (ancestryDosage A s) μ =
      2 * θ * (1 - θ) + 2 * variance (fun ω => (Θ ω : ℝ)) μ := by
  obtain ⟨hc, hcsq⟩ := ancestry_cond_moments μ Θ hΘ A hA s hlaw
  have ht := theta_memLp μ Θ hΘ
  have hγ := ancestry_memLp μ A hA s
  have hi : (∫ ω, ancestryDosage A s ω ∂μ) = 2 * θ := by
    rw [← integral_condExp hΘ.comap_le, integral_congr_ae hc, integral_const_mul, hmean]
  have hisq : (∫ ω, ancestryDosage A s ω ^ 2 ∂μ) =
      2 * θ + 2 * (∫ ω, (Θ ω : ℝ) ^ 2 ∂μ) := by
    rw [← integral_condExp hΘ.comap_le, integral_congr_ae hcsq,
      integral_add ((ht.integrable (by norm_num)).const_mul 2) (ht.integrable_sq.const_mul 2),
      integral_const_mul, integral_const_mul, hmean]
  refine ⟨hi, ?_⟩
  rw [variance_eq_sub hγ, variance_eq_sub ht]
  change (∫ ω, ancestryDosage A s ω ^ 2 ∂μ) - (∫ ω, ancestryDosage A s ω ∂μ) ^ 2 = _
  rw [hisq, hi, hmean]
  simp only [Pi.pow_apply]
  ring

private lemma genotype_memLp {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : Fin N → Fin 2 → Ω → Fin 2)
    (hA : ∀ s h, Measurable (A s h)) (Z : Fin N → Fin 2 → Fin 2 → Ω → Fin 2)
    (hZ : ∀ s h k, Measurable (Z s h k)) (s : Fin N) : MemLp (genotypeDosage A Z s) 2 μ := by
  let X := fun ω => (fun h => A s h ω, fun hk : Fin 2 × Fin 2 => Z s hk.1 hk.2 ω)
  have hX : Measurable X := (Measurable.of_eval (hA s)).prodMk
    (Measurable.of_eval (fun hk => hZ s hk.1 hk.2))
  exact finite_memLp μ X hX (fun x => ∑ h : Fin 2,
    ((x.1 h).val * (x.2 (h, 1)).val + (1 - (x.1 h).val) * (x.2 (h, 0)).val))

private lemma allele_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → Fin 2) (q : unitInterval) (hlaw : HasLaw X (bernoulliMeasure (1 : Fin 2) 0 q) μ) :
    (∫ ω, ((X ω).val : ℝ) ∂μ) = (q : ℝ) := by
  have hi := hlaw.integral_comp
    (measurable_of_finite (fun a : Fin 2 => (a.val : ℝ))).aestronglyMeasurable
  simpa [Function.comp_def, integral_bernoulliMeasure, smul_eq_mul] using hi

private lemma allele_product_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → Fin 2) (hX : Measurable X) (hY : Measurable Y) (q r : unitInterval)
    (hXL : HasLaw X (bernoulliMeasure (1 : Fin 2) 0 q) μ)
    (hYL : HasLaw Y (bernoulliMeasure (1 : Fin 2) 0 r) μ) (hXY : IndepFun X Y μ) :
    (∫ ω, ((X ω).val : ℝ) * ((Y ω).val : ℝ) ∂μ) = (q : ℝ) * (r : ℝ) := by
  rw [hXY.integral_fun_comp_mul_comp hX.aemeasurable hY.aemeasurable
    (measurable_of_finite (fun a : Fin 2 => (a.val : ℝ))).aestronglyMeasurable
    (measurable_of_finite (fun a : Fin 2 => (a.val : ℝ))).aestronglyMeasurable,
    allele_mean μ X q hXL, allele_mean μ Y r hYL]

private lemma finite_condExp {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [Finite S] [MeasurableSingletonClass S] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (hX : Measurable X) (Y : Ω → ℝ) (hY : Measurable Y)
    (hXY : IndepFun Y X μ) :
    μ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[μ] (fun _ => ∫ ω, Y ω ∂μ) := by
  exact condExp_indep_eq hY.comap_le hX.comap_le
    (comap_measurable Y).stronglyMeasurable hXY

private lemma genotype_cond_haplotypes {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Fin N → Fin 2 → Ω → Fin 2) (hA : ∀ s h, Measurable (A s h))
    (Z : Fin N → Fin 2 → Fin 2 → Ω → Fin 2) (hZ : ∀ s h k, Measurable (Z s h k))
    (p : Fin N → Fin 2 → unitInterval)
    (hlaw : ∀ s h k, HasLaw (Z s h k) (bernoulliMeasure (1 : Fin 2) 0 (p s k)) μ)
    (hind : ∀ s, IndepFun (fun ω (hk : Fin 2 × Fin 2) => Z s hk.1 hk.2 ω)
      (fun ω (sh : Fin N × Fin 2) => A sh.1 sh.2 ω) μ) (s : Fin N) :
    μ[genotypeDosage A Z s |
        MeasurableSpace.comap (fun ω (sh : Fin N × Fin 2) => A sh.1 sh.2 ω) inferInstance] =ᵐ[μ]
      (fun ω => 2 * (p s 0 : ℝ) + ((p s 1 : ℝ) - (p s 0 : ℝ)) * ancestryDosage A s ω) := by
  let mΩ : MeasurableSpace Ω := inferInstance
  let B := fun ω (sh : Fin N × Fin 2) => A sh.1 sh.2 ω
  let m := MeasurableSpace.comap B inferInstance
  let : MeasurableSpace Ω := mΩ
  let a := fun h ω => ((A s h ω).val : ℝ)
  let z := fun h k ω => ((Z s h k ω).val : ℝ)
  have hB : Measurable B := Measurable.of_eval (fun sh => hA sh.1 sh.2)
  have ha (h : Fin 2) : StronglyMeasurable[m] (a h) :=
    ((measurable_of_finite (fun b : (Fin N × Fin 2 → Fin 2) => ((b (s, h)).val : ℝ))).comp
      (comap_measurable B)).stronglyMeasurable
  have hz (h k : Fin 2) : Measurable (z h k) :=
    (measurable_of_finite (fun u : Fin 2 => (u.val : ℝ))).comp (hZ s h k)
  have hzint (h k : Fin 2) : Integrable (z h k) μ :=
    (finite_memLp μ (Z s h k) (hZ s h k) (fun u => (u.val : ℝ))).integrable (by norm_num)
  have haint (h : Fin 2) : MemLp (a h) 2 μ :=
    finite_memLp μ (A s h) (hA s h) (fun u => (u.val : ℝ))
  have hzmem (h k : Fin 2) : MemLp (z h k) 2 μ :=
    finite_memLp μ (Z s h k) (hZ s h k) (fun u => (u.val : ℝ))
  have hzce (h k : Fin 2) : μ[z h k | m] =ᵐ[μ] (fun _ => (p s k : ℝ)) := by
    have hzi : IndepFun (z h k) B μ := (hind s).comp
      (measurable_of_finite (fun v : Fin 2 × Fin 2 → Fin 2 => ((v (h,k)).val : ℝ)))
      measurable_id
    have hm : (∫ ω, z h k ω ∂μ) = (p s k : ℝ) :=
      allele_mean μ (Z s h k) (p s k) (hlaw s h k)
    simpa only [hm] using finite_condExp μ B hB (z h k) (hz h k) hzi
  have hterm (h : Fin 2) :
      μ[fun ω => a h ω * z h 1 ω + (1 - a h ω) * z h 0 ω | m] =ᵐ[μ]
        (fun ω => a h ω * (p s 1 : ℝ) + (1 - a h ω) * (p s 0 : ℝ)) := by
    have hi1 := (haint h).integrable_mul (hzmem h 1)
    have hi0 := ((memLp_const 1).sub (haint h)).integrable_mul (hzmem h 0)
    have ht1 := condExp_mul_of_stronglyMeasurable_left (ha h) hi1 (hzint h 1)
    have ht0 := condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_const.sub (ha h))
      hi0 (hzint h 0)
    have hsum := condExp_add hi1 hi0 m
    filter_upwards [ht1, ht0, hsum, hzce h 1, hzce h 0] with ω ht1 ht0 hsum hz1 hz0
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply] at ht1 ht0 hsum
    change μ[a h * z h 1 + ((fun _ => 1) - a h) * z h 0 | m] ω = _
    rw [hsum, ht1, ht0, hz1, hz0]
  have hi (h : Fin 2) : Integrable
      (fun ω => a h ω * z h 1 ω + (1 - a h ω) * z h 0 ω) μ :=
    ((haint h).integrable_mul (hzmem h 1)).add
      (((memLp_const 1).sub (haint h)).integrable_mul (hzmem h 0))
  have hsum := condExp_add (hi 0) (hi 1) m
  filter_upwards [hsum, hterm 0, hterm 1] with ω hs h0 h1
  simp only [Pi.add_apply] at hs
  change μ[(fun ω => a 0 ω * z 0 1 ω + (1 - a 0 ω) * z 0 0 ω) +
    (fun ω => a 1 ω * z 1 1 ω + (1 - a 1 ω) * z 1 0 ω) | m] ω = _ at hs
  have hg : genotypeDosage A Z s = (fun ω => a 0 ω * z 0 1 ω + (1 - a 0 ω) * z 0 0 ω) +
      (fun ω => a 1 ω * z 1 1 ω + (1 - a 1 ω) * z 1 0 ω) := by
    ext u
    simp only [genotypeDosage, Fin.sum_univ_two]
    rfl
  rw [hg]
  calc
    _ = μ[fun ω => a 0 ω * z 0 1 ω + (1 - a 0 ω) * z 0 0 ω | m] ω +
        μ[fun ω => a 1 ω * z 1 1 ω + (1 - a 1 ω) * z 1 0 ω | m] ω := hs
    _ = (a 0 ω * (p s 1 : ℝ) + (1 - a 0 ω) * (p s 0 : ℝ)) +
        (a 1 ω * (p s 1 : ℝ) + (1 - a 1 ω) * (p s 0 : ℝ)) := by rw [h0, h1]
    _ = _ := by dsimp [a, ancestryDosage]; ring

private lemma genotype_cond_dosages {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Fin N → Fin 2 → Ω → Fin 2) (hA : ∀ s h, Measurable (A s h))
    (Z : Fin N → Fin 2 → Fin 2 → Ω → Fin 2) (hZ : ∀ s h k, Measurable (Z s h k))
    (p : Fin N → Fin 2 → unitInterval)
    (hlaw : ∀ s h k, HasLaw (Z s h k) (bernoulliMeasure (1 : Fin 2) 0 (p s k)) μ)
    (hind : ∀ s, IndepFun (fun ω (hk : Fin 2 × Fin 2) => Z s hk.1 hk.2 ω)
      (fun ω (sh : Fin N × Fin 2) => A sh.1 sh.2 ω) μ) (s : Fin N) :
    μ[genotypeDosage A Z s | MeasurableSpace.comap (fun ω t => ancestryDosage A t ω) inferInstance]
      =ᵐ[μ] (fun ω => 2 * (p s 0 : ℝ) +
        ((p s 1 : ℝ) - (p s 0 : ℝ)) * ancestryDosage A s ω) := by
  let mΩ : MeasurableSpace Ω := inferInstance
  let B := fun ω (sh : Fin N × Fin 2) => A sh.1 sh.2 ω
  let Γ := fun ω t => ancestryDosage A t ω
  let mB := MeasurableSpace.comap B inferInstance
  let mΓ := MeasurableSpace.comap Γ inferInstance
  let : MeasurableSpace Ω := mΩ
  have hB : Measurable B := Measurable.of_eval (fun sh => hA sh.1 sh.2)
  have hΓB : @Measurable Ω (Fin N → ℝ) mB inferInstance Γ := by
    let : MeasurableSpace Ω := mB
    refine Measurable.of_eval fun t => ?_
    exact (measurable_of_finite (fun b : Fin N × Fin 2 → Fin 2 =>
      ((b (t,0)).val : ℝ) + ((b (t,1)).val : ℝ))).comp (comap_measurable B)
  have hΓ : Measurable Γ := hΓB.mono hB.comap_le le_rfl
  have hlin : StronglyMeasurable[mΓ] (fun ω => 2 * (p s 0 : ℝ) +
      ((p s 1 : ℝ) - (p s 0 : ℝ)) * ancestryDosage A s ω) :=
    (measurable_const.add (measurable_const.mul
      ((measurable_pi_apply s).comp (comap_measurable Γ)))).stronglyMeasurable
  have hint : Integrable (fun ω => 2 * (p s 0 : ℝ) +
      ((p s 1 : ℝ) - (p s 0 : ℝ)) * ancestryDosage A s ω) μ :=
    (integrable_const _).add
      (((ancestry_memLp μ A hA s).integrable (by norm_num)).const_mul _)
  have ht := condExp_condExp_of_le (μ := μ) (m₁ := mΓ) (m₂ := mB) hΓB.comap_le hB.comap_le
    (f := genotypeDosage A Z s)
  have hh := genotype_cond_haplotypes μ A hA Z hZ p hlaw hind s
  exact ht.symm.trans ((condExp_congr_ae (m := mΓ) hh).trans
    (Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable hΓ.comap_le hlin hint)))

private lemma genotype_second_moment {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Fin N → Fin 2 → Ω → Fin 2) (hA : ∀ s h, Measurable (A s h))
    (Z : Fin N → Fin 2 → Fin 2 → Ω → Fin 2) (hZ : ∀ s h k, Measurable (Z s h k))
    (p : Fin N → Fin 2 → unitInterval)
    (hlaw : ∀ s h k, HasLaw (Z s h k) (bernoulliMeasure (1 : Fin 2) 0 (p s k)) μ)
    (hi : ∀ s, iIndepFun (fun hk : Fin 2 × Fin 2 => Z s hk.1 hk.2) μ)
    (hind : ∀ s, IndepFun (fun ω (hk : Fin 2 × Fin 2) => Z s hk.1 hk.2 ω)
      (fun ω (sh : Fin N × Fin 2) => A sh.1 sh.2 ω) μ) (s : Fin N) :
    (∫ ω, genotypeDosage A Z s ω ^ 2 ∂μ) = (∫ ω, genotypeDosage A Z s ω ∂μ) +
      2 * (p s 0 : ℝ) ^ 2 + 2 * (p s 0 : ℝ) * ((p s 1 : ℝ) - (p s 0 : ℝ)) *
        (∫ ω, ancestryDosage A s ω ∂μ) + ((p s 1 : ℝ) - (p s 0 : ℝ)) ^ 2 *
        ((∫ ω, ancestryDosage A s ω ^ 2 ∂μ) - (∫ ω, ancestryDosage A s ω ∂μ)) := by
  let B := fun ω (sh : Fin N × Fin 2) => A sh.1 sh.2 ω
  let V := fun ω (hk : Fin 2 × Fin 2) => Z s hk.1 hk.2 ω
  let a := fun h ω => ((A s h ω).val : ℝ)
  let z := fun h k ω => ((Z s h k ω).val : ℝ)
  let x := fun h ω => a h ω * z h 1 ω + (1 - a h ω) * z h 0 ω
  let w := fun (h k : Fin 2) (b : Fin N × Fin 2 → Fin 2) =>
    if k = 0 then 1 - ((b (s,h)).val : ℝ) else ((b (s,h)).val : ℝ)
  have hB : Measurable B := Measurable.of_eval (fun sh => hA sh.1 sh.2)
  have hV : Measurable V := Measurable.of_eval (fun hk => hZ s hk.1 hk.2)
  have hX : Measurable (fun ω => (B ω, V ω)) := hB.prodMk hV
  have hI (k l : Fin 2) : Integrable
      (fun ω => w 0 k (B ω) * w 1 l (B ω) * (z 0 k ω * z 1 l ω)) μ :=
    (finite_memLp μ (fun ω => (B ω, V ω)) hX (fun b =>
      w 0 k b.1 * w 1 l b.1 * (((b.2 (0,k)).val : ℝ) * ((b.2 (1,l)).val : ℝ)))).integrable
      (by norm_num)
  have hJ (k l : Fin 2) : Integrable
      (fun ω => w 0 k (B ω) * w 1 l (B ω) * ((p s k : ℝ) * (p s l : ℝ))) μ :=
    (finite_memLp μ B hB (fun b => w 0 k b * w 1 l b *
      ((p s k : ℝ) * (p s l : ℝ)))).integrable (by norm_num)
  have hr (k l : Fin 2) :
      (∫ ω, w 0 k (B ω) * w 1 l (B ω) * (z 0 k ω * z 1 l ω) ∂μ) =
      (∫ ω, w 0 k (B ω) * w 1 l (B ω) * ((p s k : ℝ) * (p s l : ℝ)) ∂μ) := by
    have hsep := (hind s).symm.integral_fun_comp_mul_comp hB.aemeasurable hV.aemeasurable
      (measurable_of_finite (fun b => w 0 k b * w 1 l b)).aestronglyMeasurable
      (measurable_of_finite (fun v : Fin 2 × Fin 2 → Fin 2 =>
        ((v (0,k)).val : ℝ) * ((v (1,l)).val : ℝ))).aestronglyMeasurable
    have hz : (∫ ω, z 0 k ω * z 1 l ω ∂μ) = (p s k : ℝ) * (p s l : ℝ) :=
      allele_product_mean μ (Z s 0 k) (Z s 1 l) (hZ s 0 k) (hZ s 1 l)
        (p s k) (p s l) (hlaw s 0 k) (hlaw s 1 l)
        ((hi s).indepFun (i := (0,k)) (j := (1,l)) (by
          intro he
          exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst he)))
    change (∫ ω, w 0 k (B ω) * w 1 l (B ω) * (z 0 k ω * z 1 l ω) ∂μ) =
      (∫ ω, w 0 k (B ω) * w 1 l (B ω) ∂μ) * (∫ ω, z 0 k ω * z 1 l ω ∂μ) at hsep
    rw [hsep, hz, integral_mul_const]
  have hc : (∫ ω, x 0 ω * x 1 ω ∂μ) =
      (∫ ω, ((p s 0 : ℝ) + ((p s 1 : ℝ) - (p s 0 : ℝ)) * a 0 ω) *
        ((p s 0 : ℝ) + ((p s 1 : ℝ) - (p s 0 : ℝ)) * a 1 ω) ∂μ) := by
    calc
      _ = ∫ ω, ∑ k : Fin 2, ∑ l : Fin 2,
          w 0 k (B ω) * w 1 l (B ω) * (z 0 k ω * z 1 l ω) ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ω => by simp [Fin.sum_univ_two, x, w, B, a]; ring
      _ = ∑ k : Fin 2, ∑ l : Fin 2,
          ∫ ω, w 0 k (B ω) * w 1 l (B ω) * (z 0 k ω * z 1 l ω) ∂μ := by
        rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hI k l))]
        apply Finset.sum_congr rfl
        intro k _
        exact integral_finsetSum _ (fun l _ => hI k l)
      _ = ∑ k : Fin 2, ∑ l : Fin 2,
          ∫ ω, w 0 k (B ω) * w 1 l (B ω) * ((p s k : ℝ) * (p s l : ℝ)) ∂μ := by
        apply Finset.sum_congr rfl
        intro k _
        exact Finset.sum_congr rfl (fun l _ => hr k l)
      _ = ∫ ω, ∑ k : Fin 2, ∑ l : Fin 2,
          w 0 k (B ω) * w 1 l (B ω) * ((p s k : ℝ) * (p s l : ℝ)) ∂μ := by
        symm
        rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hJ k l))]
        exact Finset.sum_congr rfl (fun k _ => integral_finsetSum _ (fun l _ => hJ k l))
      _ = _ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ω => by simp [Fin.sum_univ_two, w, B, a]; ring
  have hxsq (h : Fin 2) (ω : Ω) : x h ω ^ 2 = x h ω := by
    dsimp [x, a, z]
    generalize A s h ω = b
    generalize Z s h 1 ω = u
    generalize Z s h 0 ω = v
    fin_cases b <;> fin_cases u <;> fin_cases v <;> norm_num
  have hasq (h : Fin 2) (ω : Ω) : a h ω ^ 2 = a h ω := by
    dsimp [a]
    generalize A s h ω = b
    fin_cases b <;> norm_num
  have hg (ω : Ω) : genotypeDosage A Z s ω = x 0 ω + x 1 ω := by
    simp only [genotypeDosage, Fin.sum_univ_two]
    rfl
  have hcrossint : Integrable (fun ω => x 0 ω * x 1 ω) μ :=
    (finite_memLp μ (fun ω => (B ω, V ω)) hX (fun b =>
      (((b.1 (s,0)).val : ℝ) * ((b.2 (0,1)).val : ℝ) +
        (1 - ((b.1 (s,0)).val : ℝ)) * ((b.2 (0,0)).val : ℝ)) *
      (((b.1 (s,1)).val : ℝ) * ((b.2 (1,1)).val : ℝ) +
        (1 - ((b.1 (s,1)).val : ℝ)) * ((b.2 (1,0)).val : ℝ)))).integrable (by norm_num)
  have hγ := ancestry_memLp μ A hA s
  have hγint := hγ.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hpoly : (∫ ω, x 0 ω * x 1 ω ∂μ) = (p s 0 : ℝ) ^ 2 +
      (p s 0 : ℝ) * ((p s 1 : ℝ) - (p s 0 : ℝ)) * (∫ ω, ancestryDosage A s ω ∂μ) +
      (((p s 1 : ℝ) - (p s 0 : ℝ)) ^ 2 / 2) *
        ((∫ ω, ancestryDosage A s ω ^ 2 ∂μ) - (∫ ω, ancestryDosage A s ω ∂μ)) := by
    rw [hc]
    have hpw (ω : Ω) :
        ((p s 0 : ℝ) + ((p s 1 : ℝ) - (p s 0 : ℝ)) * a 0 ω) *
          ((p s 0 : ℝ) + ((p s 1 : ℝ) - (p s 0 : ℝ)) * a 1 ω) =
        (p s 0 : ℝ) ^ 2 + (p s 0 : ℝ) * ((p s 1 : ℝ) - (p s 0 : ℝ)) * ancestryDosage A s ω +
          (((p s 1 : ℝ) - (p s 0 : ℝ)) ^ 2 / 2) *
            (ancestryDosage A s ω ^ 2 - ancestryDosage A s ω) := by
      change _ = (p s 0 : ℝ) ^ 2 + (p s 0 : ℝ) * ((p s 1 : ℝ) - (p s 0 : ℝ)) *
        (a 0 ω + a 1 ω) + (((p s 1 : ℝ) - (p s 0 : ℝ)) ^ 2 / 2) *
          ((a 0 ω + a 1 ω) ^ 2 - (a 0 ω + a 1 ω))
      nlinarith [hasq 0 ω, hasq 1 ω]
    simp_rw [hpw]
    rw [integral_add (f := fun ω => (p s 0 : ℝ) ^ 2 +
        (p s 0 : ℝ) * ((p s 1 : ℝ) - (p s 0 : ℝ)) * ancestryDosage A s ω)
      (g := fun ω => (((p s 1 : ℝ) - (p s 0 : ℝ)) ^ 2 / 2) *
        (ancestryDosage A s ω ^ 2 - ancestryDosage A s ω))
      ((integrable_const _).add (hγint.const_mul _))
      ((hγ.integrable_sq.sub hγint).const_mul _),
      integral_add (f := fun _ => (p s 0 : ℝ) ^ 2)
        (g := fun ω => (p s 0 : ℝ) * ((p s 1 : ℝ) - (p s 0 : ℝ)) * ancestryDosage A s ω)
        (integrable_const _) (hγint.const_mul _), integral_const,
      integral_const_mul, integral_const_mul,
      integral_sub (f := fun ω => ancestryDosage A s ω ^ 2) hγ.integrable_sq hγint]
    simp
  calc
    _ = ∫ ω, genotypeDosage A Z s ω + 2 * (x 0 ω * x 1 ω) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω => by
        change genotypeDosage A Z s ω ^ 2 = genotypeDosage A Z s ω + 2 * (x 0 ω * x 1 ω)
        rw [hg ω]
        nlinarith [hxsq 0 ω, hxsq 1 ω]
    _ = (∫ ω, genotypeDosage A Z s ω ∂μ) + 2 * (∫ ω, x 0 ω * x 1 ω ∂μ) := by
      rw [integral_add ((genotype_memLp μ A hA Z hZ s).integrable (by norm_num))
        (hcrossint.const_mul 2), integral_const_mul]
    _ = _ := by rw [hpoly]; ring

private lemma model_moments {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Θ : Ω → unitInterval) (hΘ : Measurable Θ)
    (θ : ℝ) (hmean : (∫ ω, (Θ ω : ℝ) ∂μ) = θ)
    (A : Fin N → Fin 2 → Ω → Fin 2) (hA : ∀ s h, Measurable (A s h))
    (ha : ∀ s, ∀ᵐ q ∂μ.map Θ, condDistrib (fun ω => (A s 0 ω, A s 1 ω)) Θ μ q =
      (bernoulliMeasure (1 : Fin 2) 0 q).prod (bernoulliMeasure (1 : Fin 2) 0 q))
    (Z : Fin N → Fin 2 → Fin 2 → Ω → Fin 2) (hZ : ∀ s h k, Measurable (Z s h k))
    (p : Fin N → Fin 2 → unitInterval)
    (hlaw : ∀ s h k, HasLaw (Z s h k) (bernoulliMeasure (1 : Fin 2) 0 (p s k)) μ)
    (hi : ∀ s, iIndepFun (fun hk : Fin 2 × Fin 2 => Z s hk.1 hk.2) μ)
    (hind : ∀ s, IndepFun (fun ω (hk : Fin 2 × Fin 2) => Z s hk.1 hk.2 ω)
      (fun ω (sh : Fin N × Fin 2) => A sh.1 sh.2 ω) μ) (s : Fin N) :
    (∫ ω, genotypeDosage A Z s ω ∂μ) =
        2 * (θ * (p s 1 : ℝ) + (1 - θ) * (p s 0 : ℝ)) ∧
    (∫ ω, ancestryDosage A s ω ∂μ) = 2 * θ ∧
    variance (ancestryDosage A s) μ =
        2 * θ * (1 - θ) + 2 * variance (fun ω => (Θ ω : ℝ)) μ ∧
    variance (genotypeDosage A Z s) μ =
      2 * (θ * (1 - θ) * ((p s 1 : ℝ) - (p s 0 : ℝ)) ^ 2 +
        θ * (p s 1 : ℝ) * (1 - (p s 1 : ℝ)) +
        (1 - θ) * (p s 0 : ℝ) * (1 - (p s 0 : ℝ))) +
      2 * variance (fun ω => (Θ ω : ℝ)) μ * ((p s 1 : ℝ) - (p s 0 : ℝ)) ^ 2 := by
  obtain ⟨hγmean, hγvar⟩ := ancestry_moments μ Θ hΘ θ hmean A hA s (ha s)
  have hγ := ancestry_memLp μ A hA s
  have hg := genotype_memLp μ A hA Z hZ s
  have ht := theta_memLp μ Θ hΘ
  have hΓ : Measurable (fun ω t => ancestryDosage A t ω) := by
    refine Measurable.of_eval fun t => ?_
    exact (measurable_of_finite (fun a : Fin 2 × Fin 2 =>
      (a.1.val : ℝ) + (a.2.val : ℝ))).comp ((hA t 0).prodMk (hA t 1))
  have hce := genotype_cond_dosages μ A hA Z hZ p hlaw hind s
  have hgmean : (∫ ω, genotypeDosage A Z s ω ∂μ) =
      2 * (θ * (p s 1 : ℝ) + (1 - θ) * (p s 0 : ℝ)) := by
    rw [← integral_condExp hΓ.comap_le, integral_congr_ae hce,
      integral_add (integrable_const _) ((hγ.integrable (by norm_num)).const_mul _),
      integral_const, integral_const_mul, hγmean]
    simp only [probReal_univ, one_smul]
    ring
  have hγsq : (∫ ω, ancestryDosage A s ω ^ 2 ∂μ) =
      2 * θ + 2 * (∫ ω, (Θ ω : ℝ) ^ 2 ∂μ) := by
    have hv := variance_eq_sub hγ
    have hvt := variance_eq_sub ht
    simp only [Pi.pow_apply] at hv hvt
    rw [hγmean] at hv
    rw [hmean] at hvt
    rw [hvt] at hγvar
    nlinarith
  have hgsq := genotype_second_moment μ A hA Z hZ p hlaw hi hind s
  rw [hgmean, hγmean, hγsq] at hgsq
  refine ⟨hgmean, hγmean, hγvar, ?_⟩
  rw [variance_eq_sub hg, variance_eq_sub ht]
  simp only [Pi.pow_apply]
  rw [hgsq, hgmean, hmean]
  ring

private lemma weighted_ancestry_variance {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : Fin N → Ω → ℝ)
    (hγ : ∀ s, MemLp (γ s) 2 μ) (β c : Fin N → ℝ) (v : ℝ)
    (hvar : ∀ s, variance (γ s) μ = v)
    (hc : ∀ s, β s = 0 → c s = 0)
    (hcov : ∀ s t, s ≠ t → β s ≠ 0 → β t ≠ 0 → covariance (γ s) (γ t) μ = 0) :
    variance (fun ω => ∑ s, c s * γ s ω) μ = v * ∑ s, c s ^ 2 := by
  rw [variance_fun_sum (fun s => (hγ s).const_mul (c s))]
  have hd (s : Fin N) : (∑ t, covariance (fun ω => c s * γ s ω)
      (fun ω => c t * γ t ω) μ) = c s ^ 2 * v := by
    rw [Finset.sum_eq_single s]
    · rw [covariance_self ((hγ s).const_mul (c s)).aemeasurable,
        variance_const_mul, hvar s]
    · intro t _ hts
      rw [covariance_const_mul_left, covariance_const_mul_right]
      by_cases hs : β s = 0
      · simp [hc s hs]
      by_cases ht : β t = 0
      · simp [hc t ht]
      rw [hcov s t (Ne.symm hts) hs ht]
      ring
    · simp
  simp_rw [hd]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun s _ => mul_comm _ _)

private lemma heritability_identity {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (g γ : Fin N → Ω → ℝ)
    (hγ : ∀ s, MemLp (γ s) 2 μ) (hg : ∀ s, MemLp (g s) 2 μ)
    (hΓ : Measurable (fun ω s => γ s ω)) (θ : ℝ)
    (p : Fin N → Fin 2 → unitInterval)
    (hvar : ∀ s, variance (γ s) μ = 2 * θ * (1 - θ))
    (hgvpos : ∀ s, 0 < variance (g s) μ)
    (hce : ∀ s, μ[g s | MeasurableSpace.comap (fun ω t => γ t ω) inferInstance] =ᵐ[μ]
      (fun ω => 2 * (p s 0 : ℝ) + ((p s 1 : ℝ) - (p s 0 : ℝ)) * γ s ω))
    (β : Fin N → ℝ) (ε : Ω → ℝ) (hε : MemLp ε 2 μ)
    (hne : IndepFun ε (fun ω => (fun s => g s ω, fun s => γ s ω)) μ)
    (hcov : ∀ s t, s ≠ t → β s ≠ 0 → β t ≠ 0 → covariance (γ s) (γ t) μ = 0) :
    ancestryHeritability μ γ (phenotype μ g β ε) =
      2 * θ * (1 - θ) * snpHeritability β * causalDifferentiation μ g p β := by
  let mΩ : MeasurableSpace Ω := inferInstance
  let Γ := fun ω s => γ s ω
  let m := MeasurableSpace.comap Γ inferInstance
  let : MeasurableSpace Ω := mΩ
  let c := fun s => β s * ((p s 1 : ℝ) - (p s 0 : ℝ)) / Real.sqrt (variance (g s) μ)
  let d := fun s => β s * (2 * (p s 0 : ℝ) - (∫ ω, g s ω ∂μ)) / Real.sqrt (variance (g s) μ)
  have htermint (s : Fin N) : Integrable (fun ω => β s * standardizedGenotype μ g s ω) μ := by
    have ht := ((hg s).sub (memLp_const (∫ ω, g s ω ∂μ))).const_mul
      (β s / Real.sqrt (variance (g s) μ))
    convert ht.integrable (by norm_num) using 1
    ext ω
    dsimp [standardizedGenotype]
    ring
  have hterm (s : Fin N) : μ[fun ω => β s * standardizedGenotype μ g s ω | m] =ᵐ[μ]
      (fun ω => c s * γ s ω + d s) := by
    have hs := condExp_sub ((hg s).integrable (by norm_num))
      (integrable_const (∫ ω, g s ω ∂μ)) m
    have hm := condExp_smul (μ := μ) (β s / Real.sqrt (variance (g s) μ))
      (g s - fun _ => ∫ ω, g s ω ∂μ) m
    have ht : (fun ω => β s * standardizedGenotype μ g s ω) =
        (β s / Real.sqrt (variance (g s) μ)) • (g s - fun _ => ∫ ω, g s ω ∂μ) := by
      ext ω
      dsimp [standardizedGenotype]
      ring
    rw [ht]
    filter_upwards [hs, hm, hce s] with ω hs hm hce
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hs hm
    rw [hm, hs, condExp_const hΓ.comap_le, hce]
    dsimp [c, d]
    ring
  have hnoise : μ[ε | m] =ᵐ[μ] (fun _ => ∫ ω, ε ω ∂μ) := by
    let e := hε.aestronglyMeasurable.mk ε
    have he : Measurable e := hε.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hae : ε =ᵐ[μ] e := hε.aestronglyMeasurable.ae_eq_mk
    have hni : IndepFun e Γ μ :=
      ((hne.comp measurable_id measurable_snd).congr hae Filter.EventuallyEq.rfl)
    have hci := condExp_indep_eq he.comap_le hΓ.comap_le
      (comap_measurable e).stronglyMeasurable hni
    rw [integral_congr_ae hae]
    exact (condExp_congr_ae hae).trans hci
  have hsumint : Integrable (fun ω => ∑ s, β s * standardizedGenotype μ g s ω) μ :=
    integrable_finsetSum _ (fun s _ => htermint s)
  have hsum := condExp_finsetSum (fun s (_ : s ∈ Finset.univ) => htermint s) m
  have hlinear : μ[phenotype μ g β ε | m] =ᵐ[μ]
      (fun ω => (∑ s, c s * γ s ω) + ((∑ s, d s) + (∫ ω, ε ω ∂μ))) := by
    have hadd := condExp_add hsumint (hε.integrable (by norm_num)) m
    have hterms : ∀ᵐ ω ∂μ, ∀ s, μ[fun ω => β s * standardizedGenotype μ g s ω | m] ω =
        c s * γ s ω + d s := (Filter.eventually_all).2 hterm
    filter_upwards [hsum, hadd, hterms, hnoise] with ω hs ha ht hn
    change μ[(fun ω => ∑ s, β s * standardizedGenotype μ g s ω) + ε | m] ω = _
    simp only [Pi.add_apply] at ha
    rw [ha, hn]
    change μ[∑ s, (fun ω => β s * standardizedGenotype μ g s ω) | m] ω = _ at hs
    simp only [Finset.sum_apply] at hs
    have hsumfun : (∑ s, (fun ω => β s * standardizedGenotype μ g s ω)) =
        (fun ω => ∑ s, β s * standardizedGenotype μ g s ω) := by
      ext u
      exact Finset.sum_apply _ _ _
    rw [hsumfun] at hs
    rw [hs]
    simp_rw [ht]
    rw [Finset.sum_add_distrib]
    ring
  have hv : ancestryHeritability μ γ (phenotype μ g β ε) =
      2 * θ * (1 - θ) * ∑ s, c s ^ 2 := by
    unfold ancestryHeritability
    rw [variance_congr hlinear, variance_add_const
      (memLp_finsetSum _ (fun s _ => (hγ s).const_mul (c s))).aestronglyMeasurable]
    exact weighted_ancestry_variance μ γ hγ β c (2 * θ * (1 - θ)) hvar
      (fun s hs => by simp [c, hs]) hcov
  have hc (s : Fin N) : c s ^ 2 = β s ^ 2 *
      (((p s 1 : ℝ) - (p s 0 : ℝ)) ^ 2 / variance (g s) μ) := by
    dsimp [c]
    rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt (hgvpos s))]
    ring
  rw [hv]
  simp_rw [hc]
  by_cases hh : snpHeritability β = 0
  · have hb (s : Fin N) : β s = 0 := by
      have hs : β s ^ 2 ≤ snpHeritability β :=
        Finset.single_le_sum (fun t _ => sq_nonneg (β t)) (Finset.mem_univ s)
      rw [hh] at hs
      nlinarith [sq_nonneg (β s)]
    simp [hb, hh]
  · unfold causalDifferentiation
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    have hcancel : snpHeritability β * (β s ^ 2 / snpHeritability β) = β s ^ 2 := by
      field_simp
    calc
      _ = (2 * θ * (1 - θ)) * ((snpHeritability β * (β s ^ 2 / snpHeritability β)) *
          (((p s 1 : ℝ) - (p s 0 : ℝ)) ^ 2 / variance (g s) μ)) := by rw [hcancel]
      _ = _ := by ring

/-- **Heritability explained by local ancestry in a two-way admixed population.** At finitely
many biallelic SNPs, both ancestral allele frequencies lie in `(0, 1)`. The global ancestry
proportion `Θ` has mean `θ ∈ (0, 1)`. Conditional on `Θ`, the maternal and paternal ancestries
at each SNP are independent Bernoulli draws. The four ancestral allele draws at a SNP are
independent Bernoulli draws, independent of global ancestry and the full haplotype ancestry
vector. No independence of local ancestries at different SNPs is required by this model.

The genotype and ancestry means and the total-variance formulas hold for varying `Θ`;
genotype variance gains the matching term `2 Var(Θ) (p₁ - p₀)²`. If `Θ = θ` almost surely,
the stated ancestry and genotype variance formulas hold, and then, for a variance-one additive
phenotype with environmental noise independent of the joint genotype and ancestry vectors,
uncorrelated local ancestry at distinct causal SNPs gives exactly
`hγ² = 2 θ (1 - θ) h² F_STC`. The conditional expectation uses the entire dosage vector.
Measurability and square-integrable noise express the usual probability-model requirements;
for measurable noise, the latter also follows from finite phenotype variance since the finite
genotype sum is bounded.

For varying global ancestry, `ancestryMixedModel`, `ancestryVarianceRatio`, and
`pluginHeritability` describe the empirical-variance plug-in procedure, with global ancestry and
principal components as fixed effects. No exact identity or approximation error bound for that
procedure is asserted.

Source: N. Zaitlen, B. Pasaniuc, S. Sankararaman et al., "Leveraging population admixture to
characterize the heritability of complex traits", Nature Genetics 46 (2014), Online Methods,
equations (1)–(15), https://doi.org/10.1038/ng.3139. Equation (4) in the source is an
approximation with empirically estimated local-ancestry variance. The source does not prove the
variance formulas for varying `Θ` (its equations (2) and (4) omit the `Var(Θ)` terms), and it
states equations (8) and (10) as approximations without the hypothesis of uncorrelated local
ancestry, so it does not prove the exact identity under that hypothesis. -/
public theorem ancestryHeritability_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ}
    (Θ : Ω → unitInterval) (θ : ℝ) (hΘ : Measurable Θ)
    (hθ : 0 < θ ∧ θ < 1) (hmean : (∫ ω, (Θ ω : ℝ) ∂μ) = θ)
    (p : Fin N → Fin 2 → unitInterval)
    (hp : ∀ s k, 0 < (p s k : ℝ) ∧ (p s k : ℝ) < 1)
    (A : Fin N → Fin 2 → Ω → Fin 2)
    (hA : ∀ s h, Measurable (A s h))
    (hancestryLaw : ∀ s, ∀ᵐ q ∂μ.map Θ,
      condDistrib (fun ω => (A s 0 ω, A s 1 ω)) Θ μ q =
        (bernoulliMeasure (1 : Fin 2) 0 q).prod (bernoulliMeasure (1 : Fin 2) 0 q))
    (Z : Fin N → Fin 2 → Fin 2 → Ω → Fin 2)
    (hZ : ∀ s h k, Measurable (Z s h k))
    (halleleLaw : ∀ s h k, HasLaw (Z s h k) (bernoulliMeasure (1 : Fin 2) 0 (p s k)) μ)
    (halleleIndep : ∀ s, iIndepFun (fun hk : Fin 2 × Fin 2 => Z s hk.1 hk.2) μ)
    (halleleAncestryIndep : ∀ s,
      IndepFun (fun ω (hk : Fin 2 × Fin 2) => Z s hk.1 hk.2 ω)
        (fun ω => (Θ ω, fun sh : Fin N × Fin 2 => A sh.1 sh.2 ω)) μ) :
    (∀ s,
      (∫ ω, genotypeDosage A Z s ω ∂μ) =
        2 * (θ * (p s 1 : ℝ) + (1 - θ) * (p s 0 : ℝ)) ∧
      (∫ ω, ancestryDosage A s ω ∂μ) = 2 * θ ∧
      variance (ancestryDosage A s) μ =
        2 * θ * (1 - θ) + 2 * variance (fun ω => (Θ ω : ℝ)) μ ∧
      variance (genotypeDosage A Z s) μ =
        2 * (θ * (1 - θ) * ((p s 1 : ℝ) - (p s 0 : ℝ)) ^ 2 +
          θ * (p s 1 : ℝ) * (1 - (p s 1 : ℝ)) +
          (1 - θ) * (p s 0 : ℝ) * (1 - (p s 0 : ℝ))) +
          2 * variance (fun ω => (Θ ω : ℝ)) μ *
            ((p s 1 : ℝ) - (p s 0 : ℝ)) ^ 2) ∧
    ((∀ᵐ ω ∂μ, (Θ ω : ℝ) = θ) →
      (∀ s,
        variance (ancestryDosage A s) μ = 2 * θ * (1 - θ) ∧
        variance (genotypeDosage A Z s) μ =
          2 * (θ * (1 - θ) * ((p s 1 : ℝ) - (p s 0 : ℝ)) ^ 2 +
            θ * (p s 1 : ℝ) * (1 - (p s 1 : ℝ)) +
            (1 - θ) * (p s 0 : ℝ) * (1 - (p s 0 : ℝ)))) ∧
      ∀ (β : Fin N → ℝ) (ε : Ω → ℝ), MemLp ε 2 μ →
        IndepFun ε
          (fun ω => (fun s => genotypeDosage A Z s ω, fun s => ancestryDosage A s ω)) μ →
        variance (phenotype μ (genotypeDosage A Z) β ε) μ = 1 →
        (∀ s t, s ≠ t → β s ≠ 0 → β t ≠ 0 →
          covariance (ancestryDosage A s) (ancestryDosage A t) μ = 0) →
        ancestryHeritability μ (ancestryDosage A)
            (phenotype μ (genotypeDosage A Z) β ε) =
          2 * θ * (1 - θ) * snpHeritability β *
            causalDifferentiation μ (genotypeDosage A Z) p β)
    := by
  have hind : ∀ s, IndepFun (fun ω (hk : Fin 2 × Fin 2) => Z s hk.1 hk.2 ω)
      (fun ω (sh : Fin N × Fin 2) => A sh.1 sh.2 ω) μ :=
    fun s => (halleleAncestryIndep s).comp measurable_id measurable_snd
  have hm := fun s => model_moments μ Θ hΘ θ hmean A hA hancestryLaw Z hZ p
    halleleLaw halleleIndep hind s
  refine ⟨hm, ?_⟩
  intro hconstant
  have hzero : variance (fun ω => (Θ ω : ℝ)) μ = 0 := by
    rw [variance_congr hconstant]
    have hv := variance_const_add (X := fun _ : Ω => (0 : ℝ)) aestronglyMeasurable_const θ
      (μ := μ)
    have hz : variance (fun _ : Ω => (0 : ℝ)) μ = 0 := variance_zero μ
    simpa only [add_zero, hz] using hv
  have hvar : ∀ s, variance (ancestryDosage A s) μ = 2 * θ * (1 - θ) := by
    intro s
    simpa only [hzero, mul_zero, add_zero] using (hm s).2.2.1
  have hgvar : ∀ s, variance (genotypeDosage A Z s) μ =
      2 * (θ * (1 - θ) * ((p s 1 : ℝ) - (p s 0 : ℝ)) ^ 2 +
        θ * (p s 1 : ℝ) * (1 - (p s 1 : ℝ)) +
        (1 - θ) * (p s 0 : ℝ) * (1 - (p s 0 : ℝ))) := by
    intro s
    simpa only [hzero, mul_zero, zero_mul, add_zero] using (hm s).2.2.2
  refine ⟨fun s => ⟨hvar s, hgvar s⟩, ?_⟩
  intro β ε hε hnoise _ hcov
  have hgpos (s : Fin N) : 0 < variance (genotypeDosage A Z s) μ := by
    rw [hgvar s]
    have hpositive := mul_pos (mul_pos hθ.1 (hp s 1).1) (sub_pos.mpr (hp s 1).2)
    have hnonneg := mul_nonneg (mul_nonneg (le_of_lt (sub_pos.mpr hθ.2))
      (le_of_lt (hp s 0).1)) (le_of_lt (sub_pos.mpr (hp s 0).2))
    have hdiff := mul_nonneg (mul_nonneg (le_of_lt hθ.1) (le_of_lt (sub_pos.mpr hθ.2)))
      (sq_nonneg ((p s 1 : ℝ) - (p s 0 : ℝ)))
    linarith
  have hΓ : Measurable (fun ω s => ancestryDosage A s ω) := by
    refine Measurable.of_eval fun s => ?_
    exact (measurable_of_finite (fun a : Fin 2 × Fin 2 =>
      (a.1.val : ℝ) + (a.2.val : ℝ))).comp ((hA s 0).prodMk (hA s 1))
  exact heritability_identity μ (genotypeDosage A Z) (ancestryDosage A)
    (ancestry_memLp μ A hA) (genotype_memLp μ A hA Z hZ) hΓ θ p hvar hgpos
    (genotype_cond_dosages μ A hA Z hZ p halleleLaw hind) β ε hε hnoise hcov

end WantedExt.Biology.LocalAncestryHeritabilityWanted
