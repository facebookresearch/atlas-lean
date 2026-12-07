/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.Statistics.LinearModel.PopulationLeastSquaresMultiple

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transmitted and non-transmitted polygenic scores and genetic nurture

In a parent–offspring trio, let `Tm` and `Nm` be the polygenic scores of the mother's haplotype
transmitted to the child and of her other haplotype, and `Tp` and `Np` the father's. The child's
score is `C = Tm + Tp` and the parents' scores are `Pm = Tm + Nm` and `Pp = Tp + Np`. In the
linear model `Y = δ * C + ηm * Pm + ηp * Pp + ε` for the child's outcome, `δ` is the direct
genetic effect and `ηm` and `ηp` are the genetic nurture effects, the effects of the parents'
genotypes through the environment they provide. Substituting the scores gives

`Y = (δ + ηm) * Tm + ηm * Nm + (δ + ηp) * Tp + ηp * Np + ε`.

## Main results

`transmitted_nontransmitted_pgs_regression` states:

* the substitution identity above, for all values of the scores;
* the virtual-parent design: if the four haplotype scores and `ε` are square-integrable and `ε` is
  uncorrelated with each score, the slopes `(δ + ηm, ηm, δ + ηp, ηp)` on `(Tm, Nm, Tp, Np)`, with
  intercept the mean of `ε`, are a population least-squares fit of `Y`, and the only one when the
  covariance matrix of the four scores is positive definite;
* full statistical control: if `C`, `Pm`, `Pp` and `ε` are square-integrable and `ε` is
  uncorrelated with `C`, `Pm` and `Pp`, the slopes `(δ, ηm, ηp)` on `(C, Pm, Pp)`, with intercept
  the mean of `ε`, are a least-squares fit, and the only one when the covariance matrix of
  `(C, Pm, Pp)` is positive definite;
* partial statistical control: if the four haplotype scores and `ε` are square-integrable, the
  scores are pairwise uncorrelated with a common variance `h`, and `ε` is uncorrelated with each
  of them, a pair `(a, b)` of an intercept and slopes on `(C, Pm)` minimizes the expected squared
  residual if and only if `a` is the mean of `Y` minus the slopes times the means of `C` and
  `Pm`, and either `h = 0` or `b = (δ + 2/3 * ηp, ηm - 1/3 * ηp)`; on `(C, Pp)` the vector is
  `(δ + 2/3 * ηm, ηp - 1/3 * ηm)`. When `h = 0`, every slope vector is a minimizer with that
  intercept;
* if a parent's two haplotype scores are measurable, independent and identically distributed,
  and a measurable indicator, independent of the pair of haplotype scores, chooses which of the
  two haplotypes is transmitted whole, as one segregating unit (a single locus, or a haplotype
  without recombination), with any transmission probability, then the transmitted and
  non-transmitted scores are independent, and each has the law of either haplotype score.

The regressions use `isMinOn_population_least_squares_multiple_iff` and
`isMinOn_population_least_squares_multiple_iff_of_posDef`.

## References

* A. Kong, G. Thorleifsson, M. L. Frigge et al., *The nature of nurture: Effects of parental
  genotypes*, Science 359 (2018), 424–428, abstract: the term genetic nurture, for effects of
  a parent's non-transmitted alleles on the child through their effects on the parents and other
  relatives, and the comparison of the polygenic scores of the transmitted and the
  non-transmitted alleles.
* T. C. Bates, B. S. Maher, S. E. Medland et al., *The Nature of Nurture: Using a Virtual-Parent
  Design to Test Parenting Effects on Children's Educational Attainment in Genotyped Families*,
  Twin Research and Human Genetics 21 (2018), 73–83, title and abstract: the name
  virtual-parent design, and the use of the random transmission of half of a parent's genome to
  form independent scores of the transmitted alleles and of the non-transmitted alleles.
* B. Wang, J. R. Baldwin, T. Schoeler et al., *Robust genetic nurture effects on education: a
  systematic review and meta-analysis based on 38,654 families across 8 cohorts*, The American
  Journal of Human Genetics 108 (2021), 1780–1791: Introduction (the virtual-parent and
  statistical-control designs), Subjects and methods (the eligible designs, and the direct
  genetic effect as the difference of the transmitted and non-transmitted coefficients or as the
  offspring coefficient under statistical control) and Table 3, note b (partial and full
  statistical control).

The coefficients of partial statistical control are computed here; they are not taken from these
sources.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Domains.Biology.StatisticalGenetics.GeneticNurture

open MathlibExt.Probability.Statistics.LinearModel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! ### Linear combinations of uncorrelated haplotype scores -/

section Combinations

variable {H : Fin 4 → Ω → ℝ} {ε : Ω → ℝ} {h : ℝ}

/-- The covariance of two linear combinations of pairwise uncorrelated scores with a common
variance `h`. -/
private theorem covariance_comb (hH : ∀ i, MemLp (H i) 2 μ)
    (hunc : Pairwise fun i j ↦ cov[H i, H j; μ] = 0) (hvar : ∀ i, Var[H i; μ] = h)
    (c d : Fin 4 → ℝ) :
    cov[fun ω ↦ ∑ i, c i * H i ω, fun ω ↦ ∑ j, d j * H j ω; μ] = h * ∑ i, c i * d i := by
  rw [covariance_fun_sum_fun_sum (fun i ↦ (hH i).const_mul (c i))
    (fun j ↦ (hH j).const_mul (d j))]
  have hc (i j : Fin 4) : cov[H i, H j; μ] = if i = j then h else 0 := by
    split_ifs with hij
    · subst hij
      rw [covariance_self (hH i).aemeasurable, hvar]
    · exact hunc hij
  simp only [covariance_const_mul_left, covariance_const_mul_right, hc]
  simp only [Fin.sum_univ_four, Fin.isValue]
  simp
  ring

/-- The covariance of a linear combination of the scores plus `ε` with another combination, when
`ε` is uncorrelated with every score. -/
private theorem covariance_comb_add (hH : ∀ i, MemLp (H i) 2 μ) (hε : MemLp ε 2 μ)
    (hunc : Pairwise fun i j ↦ cov[H i, H j; μ] = 0) (hvar : ∀ i, Var[H i; μ] = h)
    (hεH : ∀ i, cov[ε, H i; μ] = 0) (c d : Fin 4 → ℝ) :
    cov[fun ω ↦ ∑ i, c i * H i ω + ε ω, fun ω ↦ ∑ j, d j * H j ω; μ] = h * ∑ i, c i * d i := by
  have hc : MemLp (fun ω ↦ ∑ i, c i * H i ω) 2 μ :=
    memLp_finsetSum _ fun i _ ↦ (hH i).const_mul (c i)
  have hd : MemLp (fun ω ↦ ∑ j, d j * H j ω) 2 μ :=
    memLp_finsetSum _ fun j _ ↦ (hH j).const_mul (d j)
  change cov[(fun ω ↦ ∑ i, c i * H i ω) + ε, fun ω ↦ ∑ j, d j * H j ω; μ] = _
  rw [covariance_add_left hc hε hd, covariance_comb hH hunc hvar,
    covariance_fun_sum_right (fun j ↦ (hH j).const_mul (d j)) hε]
  simp only [covariance_const_mul_right, hεH, mul_zero, Finset.sum_const_zero, add_zero]

/-- The variance of a linear combination of pairwise uncorrelated scores with a common
variance `h`. -/
private theorem variance_comb (hH : ∀ i, MemLp (H i) 2 μ)
    (hunc : Pairwise fun i j ↦ cov[H i, H j; μ] = 0) (hvar : ∀ i, Var[H i; μ] = h)
    (c : Fin 4 → ℝ) :
    Var[fun ω ↦ ∑ i, c i * H i ω; μ] = h * ∑ i, c i ^ 2 := by
  rw [← covariance_self (memLp_finsetSum _ fun i _ ↦ (hH i).const_mul (c i)).aemeasurable,
    covariance_comb hH hunc hvar]
  simp only [sq]

/-- The population least-squares regression of `Y = ∑ i, y i * H i + ε` on predictors
`X l = ∑ i, A l i * H i`, for pairwise uncorrelated scores `H i` with a common variance `h` and an
`ε` uncorrelated with them. If `β` solves the normal equations in the coefficients and the rows
of `A` are linearly independent, the minimizers are the pairs `(a, b)` with
`a = E[Y] - ∑ l, b l * E[X l]` and either `h = 0` or `b = β`. -/
private theorem isMinOn_comb_iff {k : ℕ} {Y : Ω → ℝ} {X : Fin k → Ω → ℝ}
    (hH : ∀ i, MemLp (H i) 2 μ) (hε : MemLp ε 2 μ)
    (hunc : Pairwise fun i j ↦ cov[H i, H j; μ] = 0) (hvar : ∀ i, Var[H i; μ] = h)
    (hεH : ∀ i, cov[ε, H i; μ] = 0) (y : Fin 4 → ℝ) (A : Fin k → Fin 4 → ℝ) (β : Fin k → ℝ)
    (hY : ∀ ω, Y ω = ∑ i, y i * H i ω + ε ω) (hX : ∀ l ω, X l ω = ∑ i, A l i * H i ω)
    (hnormal : ∀ l, ∑ i, (y i - ∑ m, β m * A m i) * A l i = 0)
    (hinj : ∀ d : Fin k → ℝ, (∀ i, ∑ m, d m * A m i = 0) → d = 0) (a : ℝ) (b : Fin k → ℝ) :
    IsMinOn (fun p : ℝ × (Fin k → ℝ) ↦ ∫ ω, (Y ω - p.1 - ∑ l, p.2 l * X l ω) ^ 2 ∂μ) Set.univ
        (a, b) ↔
      (h = 0 ∨ b = β) ∧ a = μ[Y] - ∑ l, b l * μ[X l] := by
  have hXfun (l : Fin k) : X l = fun ω ↦ ∑ i, A l i * H i ω := funext (hX l)
  have hXL2 (l : Fin k) : MemLp (X l) 2 μ := by
    rw [hXfun]
    exact memLp_finsetSum _ fun i _ ↦ (hH i).const_mul (A l i)
  have hYL2 : MemLp Y 2 μ := by
    rw [show Y = fun ω ↦ ∑ i, y i * H i ω + ε ω from funext hY]
    exact (memLp_finsetSum _ fun i _ ↦ (hH i).const_mul (y i)).add hε
  -- A combination of the predictors is a combination of the scores.
  have hcomb (c : Fin k → ℝ) (ω : Ω) :
      ∑ l, c l * X l ω = ∑ i, (∑ m, c m * A m i) * H i ω := by
    simp only [hX, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  have hres : (fun ω ↦ Y ω - ∑ l, β l * X l ω) =
      fun ω ↦ ∑ i, (y i - ∑ m, β m * A m i) * H i ω + ε ω := by
    funext ω
    rw [hY, hcomb]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have hβ (l : Fin k) : cov[fun ω ↦ Y ω - ∑ j, β j * X j ω, X l; μ] = 0 := by
    rw [hres, hXfun, covariance_comb_add hH hε hunc hvar hεH, hnormal, mul_zero]
  rw [isMinOn_population_least_squares_multiple_iff hYL2 hXL2 hβ]
  have hvarb : Var[fun ω ↦ ∑ l, (b l - β l) * X l ω; μ] =
      h * ∑ i, (∑ m, (b m - β m) * A m i) ^ 2 := by
    simp only [hcomb]
    exact variance_comb hH hunc hvar _
  rw [hvarb, mul_eq_zero]
  refine and_congr_left fun _ ↦ or_congr_right ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, pow_eq_zero_iff two_ne_zero, true_implies]
  constructor
  · intro hzero
    have hd := hinj _ hzero
    funext m
    exact sub_eq_zero.mp (congrFun hd m)
  · rintro rfl i
    simp

end Combinations

/-- In a linear model `Y = ∑ i, β i * X i + ε` whose error `ε` is square-integrable and
uncorrelated with every square-integrable predictor `X i`, the model's slopes `β`, with intercept
`E[ε]`, minimize the expected squared residual, and they are its only minimizer when the
covariance matrix of the predictors is positive definite. -/
private theorem isMinOn_of_linear_model {k : ℕ} {Y ε : Ω → ℝ} {X : Fin k → Ω → ℝ}
    {β : Fin k → ℝ} (hX : ∀ i, MemLp (X i) 2 μ) (hε : MemLp ε 2 μ)
    (hεX : ∀ i, cov[ε, X i; μ] = 0) (hY : ∀ ω, Y ω = ∑ i, β i * X i ω + ε ω) :
    IsMinOn (fun p : ℝ × (Fin k → ℝ) ↦ ∫ ω, (Y ω - p.1 - ∑ i, p.2 i * X i ω) ^ 2 ∂μ) Set.univ
        (μ[ε], β) ∧
      ((Matrix.of fun i j ↦ cov[X i, X j; μ]).PosDef → ∀ (a : ℝ) (b : Fin k → ℝ),
        IsMinOn (fun p : ℝ × (Fin k → ℝ) ↦ ∫ ω, (Y ω - p.1 - ∑ i, p.2 i * X i ω) ^ 2 ∂μ)
          Set.univ (a, b) ↔ b = β ∧ a = μ[ε]) := by
  have hYfun : Y = fun ω ↦ ∑ i, β i * X i ω + ε ω := funext hY
  have hsum : MemLp (fun ω ↦ ∑ i, β i * X i ω) 2 μ :=
    memLp_finsetSum _ fun i _ ↦ (hX i).const_mul (β i)
  have hYL2 : MemLp Y 2 μ := by
    rw [hYfun]
    exact hsum.add hε
  have hres : (fun ω ↦ Y ω - ∑ j, β j * X j ω) = ε := by
    funext ω
    rw [hY]
    ring
  have hβ (i : Fin k) : cov[fun ω ↦ Y ω - ∑ j, β j * X j ω, X i; μ] = 0 := by
    rw [hres]
    exact hεX i
  have hmean : μ[Y] - ∑ i, β i * μ[X i] = μ[ε] := by
    rw [hYfun, integral_add (hsum.integrable one_le_two) (hε.integrable one_le_two),
      integral_finsetSum _ fun i _ ↦ ((hX i).const_mul (β i)).integrable one_le_two]
    simp only [integral_const_mul]
    ring
  refine ⟨?_, fun hpos a b ↦ ?_⟩
  · have hvar0 : Var[fun _ : Ω ↦ (0 : ℝ); μ] = 0 := variance_zero μ
    refine (isMinOn_population_least_squares_multiple_iff hYL2 hX hβ _ _).mpr
      ⟨by simp [hvar0], ?_⟩
    rw [hmean]
  · rw [isMinOn_population_least_squares_multiple_iff_of_posDef hYL2 hX hβ hpos, hmean]

/-! ### Transmitted and non-transmitted haplotypes under random segregation -/

/-- Under random mating, a parent's two haplotype scores are independent and identically
distributed. If an indicator independent of the pair of haplotype scores chooses which haplotype
is transmitted, whole, as one segregating unit, the transmitted and non-transmitted scores are
independent, each with the law of either haplotype score. -/
private theorem indepFun_transmitted_nontransmitted {T N X₁ X₂ : Ω → ℝ} {S : Ω → Bool}
    (hT : ∀ ω, T ω = if S ω then X₁ ω else X₂ ω) (hN : ∀ ω, N ω = if S ω then X₂ ω else X₁ ω)
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hS : Measurable S)
    (hind : X₁ ⟂ᵢ[μ] X₂) (hid : IdentDistrib X₁ X₂ μ μ)
    (hseg : S ⟂ᵢ[μ] fun ω ↦ (X₁ ω, X₂ ω)) :
    T ⟂ᵢ[μ] N ∧ IdentDistrib T X₁ μ μ ∧ IdentDistrib N X₁ μ μ := by
  set E : Set Ω := S ⁻¹' {true} with hE
  have hEm : MeasurableSet E := hS (measurableSet_singleton true)
  have hEc : S ⁻¹' {false} = Eᶜ := by
    ext ω
    simp [hE]
  have hTm : Measurable T := by
    rw [show T = fun ω ↦ if S ω = true then X₁ ω else X₂ ω from funext hT]
    exact Measurable.ite hEm hX₁ hX₂
  have hNm : Measurable N := by
    rw [show N = fun ω ↦ if S ω = true then X₂ ω else X₁ ω from funext hN]
    exact Measurable.ite hEm hX₂ hX₁
  -- The segregation indicator is independent of the pair of haplotype scores.
  have hsegE (u : Set (ℝ × ℝ)) (hu : MeasurableSet u) :
      μ (E ∩ (fun ω ↦ (X₁ ω, X₂ ω)) ⁻¹' u) = μ E * μ ((fun ω ↦ (X₁ ω, X₂ ω)) ⁻¹' u) :=
    hseg.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton true) hu
  have hsegEc (u : Set (ℝ × ℝ)) (hu : MeasurableSet u) :
      μ (Eᶜ ∩ (fun ω ↦ (X₁ ω, X₂ ω)) ⁻¹' u) = μ Eᶜ * μ ((fun ω ↦ (X₁ ω, X₂ ω)) ⁻¹' u) := by
    rw [← hEc]
    exact hseg.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton false) hu
  -- The two haplotype scores are independent and identically distributed.
  have hprod (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      μ ((fun ω ↦ (X₁ ω, X₂ ω)) ⁻¹' (s ×ˢ t)) = μ (X₁ ⁻¹' s) * μ (X₁ ⁻¹' t) := by
    rw [Set.mk_preimage_prod, hind.measure_inter_preimage_eq_mul _ _ hs ht,
      ← hid.measure_mem_eq ht]
  have hEsum : μ E + μ Eᶜ = 1 := by
    rw [measure_add_measure_compl hEm, measure_univ]
  have hdisj (A B : Set Ω) : Disjoint (E ∩ A) (Eᶜ ∩ B) :=
    Disjoint.mono Set.inter_subset_left Set.inter_subset_left disjoint_compl_right
  -- The laws of the transmitted and non-transmitted scores.
  have hmarg (s : Set ℝ) (hs : MeasurableSet s) :
      μ (T ⁻¹' s) = μ (X₁ ⁻¹' s) ∧ μ (N ⁻¹' s) = μ (X₁ ⁻¹' s) := by
    have h₁ : μ (E ∩ X₁ ⁻¹' s) = μ E * μ (X₁ ⁻¹' s) := by
      have := hsegE (s ×ˢ Set.univ) (hs.prod MeasurableSet.univ)
      rwa [Set.mk_preimage_prod, Set.preimage_univ, Set.inter_univ] at this
    have h₂ : μ (E ∩ X₂ ⁻¹' s) = μ E * μ (X₁ ⁻¹' s) := by
      have := hsegE (Set.univ ×ˢ s) (MeasurableSet.univ.prod hs)
      rwa [Set.mk_preimage_prod, Set.preimage_univ, Set.univ_inter, ← hid.measure_mem_eq hs]
        at this
    have h₃ : μ (Eᶜ ∩ X₁ ⁻¹' s) = μ Eᶜ * μ (X₁ ⁻¹' s) := by
      have := hsegEc (s ×ˢ Set.univ) (hs.prod MeasurableSet.univ)
      rwa [Set.mk_preimage_prod, Set.preimage_univ, Set.inter_univ] at this
    have h₄ : μ (Eᶜ ∩ X₂ ⁻¹' s) = μ Eᶜ * μ (X₁ ⁻¹' s) := by
      have := hsegEc (Set.univ ×ˢ s) (MeasurableSet.univ.prod hs)
      rwa [Set.mk_preimage_prod, Set.preimage_univ, Set.univ_inter, ← hid.measure_mem_eq hs]
        at this
    have hTs : T ⁻¹' s = (E ∩ X₁ ⁻¹' s) ∪ (Eᶜ ∩ X₂ ⁻¹' s) := by
      ext ω
      by_cases hω : S ω = true <;> simp [hT, hE, hω]
    have hNs : N ⁻¹' s = (E ∩ X₂ ⁻¹' s) ∪ (Eᶜ ∩ X₁ ⁻¹' s) := by
      ext ω
      by_cases hω : S ω = true <;> simp [hN, hE, hω]
    constructor
    · rw [hTs, measure_union (hdisj _ _) (hEm.compl.inter (hX₂ hs)), h₁, h₄, ← add_mul, hEsum,
        one_mul]
    · rw [hNs, measure_union (hdisj _ _) (hEm.compl.inter (hX₁ hs)), h₂, h₃, ← add_mul, hEsum,
        one_mul]
  refine ⟨?_, ⟨hTm.aemeasurable, hX₁.aemeasurable, ?_⟩, ⟨hNm.aemeasurable, hX₁.aemeasurable, ?_⟩⟩
  · rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have hTN : T ⁻¹' s ∩ N ⁻¹' t = (E ∩ (fun ω ↦ (X₁ ω, X₂ ω)) ⁻¹' (s ×ˢ t)) ∪
        (Eᶜ ∩ (fun ω ↦ (X₁ ω, X₂ ω)) ⁻¹' (t ×ˢ s)) := by
      ext ω
      by_cases hω : S ω = true <;> simp [hT, hN, hE, hω, and_comm]
    rw [hTN, measure_union (hdisj _ _) (hEm.compl.inter ((hX₁.prodMk hX₂) (ht.prod hs))),
      hsegE _ (hs.prod ht), hsegEc _ (ht.prod hs), hprod s t hs ht, hprod t s ht hs,
      (hmarg s hs).1, (hmarg t ht).2]
    calc μ E * (μ (X₁ ⁻¹' s) * μ (X₁ ⁻¹' t)) + μ Eᶜ * (μ (X₁ ⁻¹' t) * μ (X₁ ⁻¹' s))
        = (μ E + μ Eᶜ) * (μ (X₁ ⁻¹' s) * μ (X₁ ⁻¹' t)) := by ring
      _ = μ (X₁ ⁻¹' s) * μ (X₁ ⁻¹' t) := by rw [hEsum, one_mul]
  · ext s hs
    rw [Measure.map_apply hTm hs, Measure.map_apply hX₁ hs, (hmarg s hs).1]
  · ext s hs
    rw [Measure.map_apply hNm hs, Measure.map_apply hX₁ hs, (hmarg s hs).2]

/-! ### The trio model -/

/-- **Transmitted and non-transmitted polygenic scores separate direct effects from genetic
nurture.** Let `Tm` and `Nm` be the polygenic scores of the mother's haplotype transmitted to a
child and of her non-transmitted haplotype, `Tp` and `Np` those of the father, `C = Tm + Tp` the
child's score, `Pm = Tm + Nm` and `Pp = Tp + Np` the parents' scores, and
`Y = δ * C + ηm * Pm + ηp * Pp + ε` the child's outcome, with direct genetic effect `δ`, genetic
nurture effects `ηm` and `ηp`, and remainder `ε`. All are real-valued functions on a probability
space, and `E` denotes expectation. A least-squares fit of `Y` on predictors `X` is a pair
`(a, b)` of an intercept `a` and slopes `b` that minimizes the expected squared residual
`E[(Y - a - ∑ l, b l * X l)²]` over all intercepts and slopes. Then:

1. `Y = (δ + ηm) * Tm + ηm * Nm + (δ + ηp) * Tp + ηp * Np + ε`.
2. Virtual-parent design. If `Tm`, `Nm`, `Tp`, `Np` and `ε` are square-integrable and `ε` is
   uncorrelated with each of the four scores, the slopes `(δ + ηm, ηm, δ + ηp, ηp)` on
   `(Tm, Nm, Tp, Np)`, with intercept `E[ε]`, are a least-squares fit; if moreover the covariance
   matrix of the four scores is positive definite, they are the only one. The coefficient of each
   parent's non-transmitted score is that parent's genetic nurture effect, and the transmitted
   coefficient minus the non-transmitted one of the same parent is `δ`.
3. Full statistical control. If `C`, `Pm`, `Pp` and `ε` are square-integrable and `ε` is
   uncorrelated with each of `C`, `Pm` and `Pp`, the slopes `(δ, ηm, ηp)` on `(C, Pm, Pp)`, with
   intercept `E[ε]`, are a least-squares fit; if moreover the covariance matrix of `C`, `Pm` and
   `Pp` is positive definite, they are the only one.
4. Partial statistical control. Suppose `Tm`, `Nm`, `Tp`, `Np` and `ε` are square-integrable, the
   four haplotype scores are pairwise uncorrelated with a common variance `h` (random mating, no
   population structure), and `ε` is uncorrelated with each of them. Then `(a, b)` is a
   least-squares fit on `(C, Pm)` if and only if `a = E[Y] - (b 0 * E[C] + b 1 * E[Pm])` and
   either `h = 0` or `b = (δ + 2/3 * ηp, ηm - 1/3 * ηp)`. So for `h > 0` the coefficients are
   unique and the maternal one differs from `ηm` by `-ηp / 3`, while for `h = 0` every slope
   vector is a least-squares fit with that intercept. Symmetrically, on `(C, Pp)` the vector is
   `(δ + 2/3 * ηm, ηp - 1/3 * ηm)`.
5. Let a parent's two haplotype scores `X₁` and `X₂` be measurable, independent and identically
   distributed (random mating, no population structure), and let a measurable indicator `S`,
   independent of the pair `(X₁, X₂)`, choose which haplotype is transmitted, whole, as one
   segregating unit (random Mendelian segregation of a single locus, or of a haplotype without
   recombination, with any transmission probability): the transmitted score `T` is `X₁` and the
   non-transmitted score `N` is `X₂` where `S` is true, and the other way round where it is
   false. Then `T` and `N` are independent, and each has the law of `X₁`.

The term genetic nurture and the comparison of the polygenic scores of transmitted and
non-transmitted alleles are from Kong et al. (2018). The name virtual-parent design, and the use
of random transmission to form independent scores of the transmitted and non-transmitted alleles,
are from Bates et al. (2018). The two designs, and the direct genetic effect as the difference of
the transmitted and non-transmitted coefficients or as the offspring coefficient under statistical
control, are as reviewed by Wang et al. (2021). The coefficients of partial statistical control
are computed here, not taken from these sources.

Source: A. Kong, G. Thorleifsson, M. L. Frigge et al., *The nature of nurture: Effects of parental
genotypes*, Science 359 (2018), 424–428, abstract.

Source: T. C. Bates, B. S. Maher, S. E. Medland et al., *The Nature of Nurture: Using a
Virtual-Parent Design to Test Parenting Effects on Children's Educational Attainment in Genotyped
Families*, Twin Research and Human Genetics 21 (2018), 73–83, title and abstract.

Source: B. Wang, J. R. Baldwin, T. Schoeler et al., *Robust genetic nurture effects on education:
a systematic review and meta-analysis based on 38,654 families across 8 cohorts*, The American
Journal of Human Genetics 108 (2021), 1780–1791, Introduction, Subjects and methods, and Table 3,
note b. -/
theorem transmitted_nontransmitted_pgs_regression {Tm Nm Tp Np C Pm Pp ε Y : Ω → ℝ}
    {δ ηm ηp : ℝ} (hC : ∀ ω, C ω = Tm ω + Tp ω) (hPm : ∀ ω, Pm ω = Tm ω + Nm ω)
    (hPp : ∀ ω, Pp ω = Tp ω + Np ω) (hY : ∀ ω, Y ω = δ * C ω + ηm * Pm ω + ηp * Pp ω + ε ω) :
    (∀ ω, Y ω = (δ + ηm) * Tm ω + ηm * Nm ω + (δ + ηp) * Tp ω + ηp * Np ω + ε ω) ∧
    ((∀ i : Fin 4, MemLp (![Tm, Nm, Tp, Np] i) 2 μ) → MemLp ε 2 μ →
      (∀ i : Fin 4, cov[ε, ![Tm, Nm, Tp, Np] i; μ] = 0) →
      IsMinOn (fun p : ℝ × (Fin 4 → ℝ) ↦
          ∫ ω, (Y ω - p.1 - (p.2 0 * Tm ω + p.2 1 * Nm ω + p.2 2 * Tp ω + p.2 3 * Np ω)) ^ 2 ∂μ)
          Set.univ (μ[ε], ![δ + ηm, ηm, δ + ηp, ηp]) ∧
      ((Matrix.of fun i j ↦ cov[![Tm, Nm, Tp, Np] i, ![Tm, Nm, Tp, Np] j; μ]).PosDef →
        ∀ (a : ℝ) (b : Fin 4 → ℝ), IsMinOn (fun p : ℝ × (Fin 4 → ℝ) ↦
          ∫ ω, (Y ω - p.1 - (p.2 0 * Tm ω + p.2 1 * Nm ω + p.2 2 * Tp ω + p.2 3 * Np ω)) ^ 2 ∂μ)
          Set.univ (a, b) ↔ b = ![δ + ηm, ηm, δ + ηp, ηp] ∧ a = μ[ε])) ∧
    ((∀ i : Fin 3, MemLp (![C, Pm, Pp] i) 2 μ) → MemLp ε 2 μ →
      (∀ i : Fin 3, cov[ε, ![C, Pm, Pp] i; μ] = 0) →
      IsMinOn (fun p : ℝ × (Fin 3 → ℝ) ↦
          ∫ ω, (Y ω - p.1 - (p.2 0 * C ω + p.2 1 * Pm ω + p.2 2 * Pp ω)) ^ 2 ∂μ)
          Set.univ (μ[ε], ![δ, ηm, ηp]) ∧
      ((Matrix.of fun i j ↦ cov[![C, Pm, Pp] i, ![C, Pm, Pp] j; μ]).PosDef →
        ∀ (a : ℝ) (b : Fin 3 → ℝ), IsMinOn (fun p : ℝ × (Fin 3 → ℝ) ↦
          ∫ ω, (Y ω - p.1 - (p.2 0 * C ω + p.2 1 * Pm ω + p.2 2 * Pp ω)) ^ 2 ∂μ)
          Set.univ (a, b) ↔ b = ![δ, ηm, ηp] ∧ a = μ[ε])) ∧
    (∀ h : ℝ, (∀ i : Fin 4, MemLp (![Tm, Nm, Tp, Np] i) 2 μ) → MemLp ε 2 μ →
      (Pairwise fun i j : Fin 4 ↦ cov[![Tm, Nm, Tp, Np] i, ![Tm, Nm, Tp, Np] j; μ] = 0) →
      (∀ i : Fin 4, Var[![Tm, Nm, Tp, Np] i; μ] = h) →
      (∀ i : Fin 4, cov[ε, ![Tm, Nm, Tp, Np] i; μ] = 0) →
      (∀ (a : ℝ) (b : Fin 2 → ℝ), IsMinOn (fun p : ℝ × (Fin 2 → ℝ) ↦
          ∫ ω, (Y ω - p.1 - (p.2 0 * C ω + p.2 1 * Pm ω)) ^ 2 ∂μ) Set.univ (a, b) ↔
        (h = 0 ∨ b = ![δ + 2 / 3 * ηp, ηm - 1 / 3 * ηp]) ∧
          a = μ[Y] - (b 0 * μ[C] + b 1 * μ[Pm])) ∧
      (∀ (a : ℝ) (b : Fin 2 → ℝ), IsMinOn (fun p : ℝ × (Fin 2 → ℝ) ↦
          ∫ ω, (Y ω - p.1 - (p.2 0 * C ω + p.2 1 * Pp ω)) ^ 2 ∂μ) Set.univ (a, b) ↔
        (h = 0 ∨ b = ![δ + 2 / 3 * ηm, ηp - 1 / 3 * ηm]) ∧
          a = μ[Y] - (b 0 * μ[C] + b 1 * μ[Pp]))) ∧
    (∀ (T N X₁ X₂ : Ω → ℝ) (S : Ω → Bool), (∀ ω, T ω = if S ω then X₁ ω else X₂ ω) →
      (∀ ω, N ω = if S ω then X₂ ω else X₁ ω) → Measurable X₁ → Measurable X₂ → Measurable S →
      X₁ ⟂ᵢ[μ] X₂ → IdentDistrib X₁ X₂ μ μ → (S ⟂ᵢ[μ] fun ω ↦ (X₁ ω, X₂ ω)) →
      T ⟂ᵢ[μ] N ∧ IdentDistrib T X₁ μ μ ∧ IdentDistrib N X₁ μ μ) := by
  have hdecomp (ω : Ω) :
      Y ω = (δ + ηm) * Tm ω + ηm * Nm ω + (δ + ηp) * Tp ω + ηp * Np ω + ε ω := by
    rw [hY, hC, hPm, hPp]
    ring
  refine ⟨hdecomp, fun hL2 hε hεH ↦ ?_, fun hL2 hε hεX ↦ ?_, fun h hL2 hε hunc hvar hεH ↦ ?_,
    fun T N X₁ X₂ S hT hN hX₁ hX₂ hS hind hid hseg ↦
      indepFun_transmitted_nontransmitted hT hN hX₁ hX₂ hS hind hid hseg⟩
  · -- the virtual-parent design
    have key := isMinOn_of_linear_model (Y := Y) (X := ![Tm, Nm, Tp, Np])
      (β := ![δ + ηm, ηm, δ + ηp, ηp]) hL2 hε hεH
      (fun ω ↦ by rw [hdecomp]; simp [Fin.sum_univ_four])
    simpa [Fin.sum_univ_four] using key
  · -- full statistical control
    have key := isMinOn_of_linear_model (Y := Y) (X := ![C, Pm, Pp]) (β := ![δ, ηm, ηp]) hL2 hε
      hεX
      (fun ω ↦ by rw [hY]; simp [Fin.sum_univ_three])
    simpa [Fin.sum_univ_three] using key
  set H : Fin 4 → Ω → ℝ := ![Tm, Nm, Tp, Np] with hH_def
  have hYH (ω : Ω) : Y ω = ∑ i, ![δ + ηm, ηm, δ + ηp, ηp] i * H i ω + ε ω := by
    rw [hdecomp]
    simp [Fin.sum_univ_four, hH_def]
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
  · -- partial statistical control, maternal score
    have key := isMinOn_comb_iff (X := ![C, Pm]) hL2 hε hunc hvar hεH
      ![δ + ηm, ηm, δ + ηp, ηp] ![![1, 0, 1, 0], ![1, 1, 0, 0]]
      ![δ + 2 / 3 * ηp, ηm - 1 / 3 * ηp] hYH
      (fun l ω ↦ by fin_cases l <;> simp [Fin.sum_univ_four, hH_def, hC, hPm])
      (fun l ↦ by fin_cases l <;> simp [Fin.sum_univ_four, Fin.sum_univ_two] <;> ring)
      (fun d hd ↦ by
        have h0 := hd 0
        have h1 := hd 1
        have h2 := hd 2
        simp [Fin.sum_univ_two] at h0 h1 h2
        funext m
        fin_cases m <;> simp <;> linarith) a b
    simpa [Fin.sum_univ_two] using key
  · -- partial statistical control, paternal score
    have key := isMinOn_comb_iff (X := ![C, Pp]) hL2 hε hunc hvar hεH
      ![δ + ηm, ηm, δ + ηp, ηp] ![![1, 0, 1, 0], ![0, 0, 1, 1]]
      ![δ + 2 / 3 * ηm, ηp - 1 / 3 * ηm] hYH
      (fun l ω ↦ by fin_cases l <;> simp [Fin.sum_univ_four, hH_def, hC, hPp])
      (fun l ↦ by fin_cases l <;> simp [Fin.sum_univ_four, Fin.sum_univ_two] <;> ring)
      (fun d hd ↦ by
        have h0 := hd 0
        have h2 := hd 2
        have h3 := hd 3
        simp [Fin.sum_univ_two] at h0 h2 h3
        funext m
        fin_cases m <;> simp <;> linarith) a b
    simpa [Fin.sum_univ_two] using key

end Domains.Biology.StatisticalGenetics.GeneticNurture
