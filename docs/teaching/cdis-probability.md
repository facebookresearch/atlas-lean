# CDIS probability: a reading guide

This page maps the probability chapters of CDIS (*Calcul Différentiel, Intégral et Stochastique*),
the course of Mines Paris by Sébastien Boisgérault, Thomas Romary, Emilie Chautru and Pauline
Bernard, to Lean declarations. It covers the chapters Probabilités I to V of the course's
repository [boisgera/CDIS](https://github.com/boisgera/CDIS) at commit `afa15a2`: one entry per
statement, in course order, naming the declaration that proves it, or the declarations it follows
from and how, or which part is formalized, or saying that it is not formalized; then the places
where the Lean proves something other than what the course writes.

## Credit and licence

The course is the work of its authors and is licensed under
[CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). This page quotes the
course's chapter, section and statement titles (for example "Theorem (Inégalité de Markov)");
these quotations remain subject to CC BY-NC-SA 4.0. Everything else on this page, and the Lean
code it links, is under the repository [LICENSE](../../LICENSE). The statements are paraphrased in
English; no course prose or proof is reproduced.

## How to read the entries

The course's tagged statements are numbered 0 to 101 in order through the five chapters. Ids 0 and
1 (the sample space and events) only fix vocabulary, and id 91 (a pseudo-random number generator)
describes an algorithm without stating a result; they have no entry. Each of the other 99 has one.

Names are Lean declarations of Mathlib v4.36.0 or of this repository. Each entry has one of these
dispositions.

- **Mathlib**: Mathlib states the result. Several names mean that the course statement is their
  conjunction, or follows from them in one step that the entry describes.
- **Root**: a declaration of the root libraries states it, in the linked file.
- **Added**: a declaration of `MathlibExt` added from the course's former formalization states it,
  or the entry describes the one step from such a declaration to the course's form.
- **Partial**: the named declarations prove part of the statement; the entry says which part.
- **Not formalized**: no declaration states it.

Where an entry says that the course's form follows from a declaration, the linked `MathlibExtTest`
file checks that step.

Densities are functions to `ℝ≥0∞` or real functions read through `ENNReal.ofReal`, and the law
with density `f` with respect to a measure `ν` is `ν.withDensity f`. The law of a random variable
`X` under `P` is `P.map X`, and `HasLaw X μ P` says that it is `μ`.

## Probabilités I

### Probabilités des événements

| Id | Course statement | Lean | Disposition |
|---|---|---|---|
| 2 | Definition (Tribu) | `MeasurableSpace` | Mathlib |
| 3 | Definition (Probabilité) | `MeasureTheory.IsProbabilityMeasure` | Mathlib |
| 4 | Definition (Propriété presque-sûre) | `MeasureTheory.ae` (`∀ᵐ`) | Mathlib |
| 5 | Proposition (Propriétés élémentaires) | `MeasureTheory.measureReal_nonneg`, `MeasureTheory.measureReal_le_one`, `MeasureTheory.probReal_compl_eq_one_sub`, `MeasureTheory.measureReal_mono`, `MeasureTheory.measureReal_union_add_inter`, `MeasureTheory.measureReal_biUnion_finset_le` (Boole), `MeasureTheory.measureReal_biUnion_eq_sum_powerset` (Poincaré, with the sign corrected, see [Corrections](#corrections-to-the-course)) | Mathlib |
| 6 | Theorem (Théorème de la continuité monotone) | `MeasureTheory.tendsto_measure_iUnion_atTop` | Mathlib |
| 7 | Proposition (Une majoration bien utile) | `MeasureTheory.measure_iUnion_le` | Mathlib |
| 8 | Definition (Probabilité conditionnelle) | `ProbabilityTheory.cond` (written `P[\|B]`), `ProbabilityTheory.cond_apply` | Mathlib |
| 9 | Proposition (Conséquences) | `ProbabilityTheory.cond_isProbabilityMeasure`, `ProbabilityTheory.cond_mul_eq_inter` | Mathlib |
| 10 | Proposition (Formule des probabilités totales) | `ProbabilityTheory.measure_eq_tsum_cond_mul`, for a countable family of pairwise disjoint events covering almost every outcome, with no positivity assumption ([ConditionalProbability.lean](../../MathlibExt/Probability/ConditionalProbability.lean)) | Added |
| 11 | Proposition (Formule de Bayes) | follows in one step from `ProbabilityTheory.cond_eq_inv_mul_cond_mul` (Bayes' formula for two events), with `ProbabilityTheory.measure_eq_tsum_cond_mul` for the denominator ([ConditionalProbability.lean](../../MathlibExt/Probability/ConditionalProbability.lean), [test](../../MathlibExtTest/Probability/ConditionalProbability.lean)) | Mathlib and Added |
| 12 | Definition (Indépendance de deux événements) | `ProbabilityTheory.IndepSet` | Mathlib |
| 13 | Proposition (complements of independent events are independent) | follows in one step from `ProbabilityTheory.Indep.indepSet_of_measurableSet` with `MeasurableSpace.measurableSet_generateFrom`: the independence of two events is that of the σ-algebras they generate, which contain the complements ([test](../../MathlibExtTest/Probability/Independence/Blocks.lean)) | Mathlib |
| 14 | Definition (Indépendance de n événements) | `ProbabilityTheory.iIndepSet` | Mathlib |

### Variables aléatoires

| Id | Course statement | Lean | Disposition |
|---|---|---|---|
| 15 | Proposition (Loi d'une variable aléatoire) | `MeasurableSpace.map`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.isProbabilityMeasure_map_iff` | Mathlib |
| 16 | Definition (Tribu engendrée) | `MeasurableSpace.generateFrom` | Mathlib |
| 17 | Definition (Tribu borélienne sur ℝ) | `borel` | Mathlib |
| 18 | Proposition (Définition alternative) | `Real.borel_eq_generateFrom_Iic_rat` (half-lines with rational endpoints, as in the course) | Mathlib |
| 19 | Definition (Variable aléatoire réelle) | `Measurable` | Mathlib |
| 20 | Definition (Loi d'une variable aléatoire réelle) | `MeasureTheory.Measure.map` | Mathlib |
| 21 | Proposition (Composition) | `Continuous.measurable`, `Measurable.of_eval` | Mathlib |
| 22 | Proposition (Conséquences) | `Measurable.add`, `Measurable.mul`, `Measurable.div`, `Measurable.iSup`, `Measurable.iInf`, `measurable_of_tendsto_metrizable`, `measurable_indicator_const_iff` | Mathlib |
| 23 | Definition (Fonction de répartition) | `ProbabilityTheory.cdf` | Mathlib |
| 24 | Theorem (La fonction de répartition caractérise la probabilité) | `MeasureTheory.Measure.eq_of_cdf` | Mathlib |
| 25 | Theorem (Caractérisation de la fonction de répartition) | `ProbabilityTheory.monotone_cdf`, `ProbabilityTheory.tendsto_cdf_atBot`, `ProbabilityTheory.tendsto_cdf_atTop` and `StieltjesFunction.right_continuous` (necessity); `StieltjesFunction.measure`, `ProbabilityTheory.cdf_measure_stieltjesFunction` and `MeasureTheory.Measure.eq_of_cdf` (existence and uniqueness); also `MathlibExt.Probability.StieltjesMeasureConstruction.exists_unique_probabilityMeasure_of_stieltjes` ([StieltjesMeasureConstruction.lean](../../MathlibExt/Probability/StieltjesMeasureConstruction.lean)) | Mathlib |
| 26 | Definition (Densité de probabilité) | for `f ≥ 0` integrable with `∫ f = 1`, the law with density `f` is a probability measure (`ProbabilityTheory.isProbabilityMeasure_withDensity_ofReal`) with distribution function `x ↦ ∫_{(-∞, x]} f` (`ProbabilityTheory.cdf_withDensity_ofReal_eq_integral`) ([CDF.lean](../../MathlibExt/Probability/Density/CDF.lean)) | Added |
| 27 | Definition (Variable aléatoire réelle à densité) | `MeasureTheory.HasPDF` (the law has a density); `ProbabilityTheory.cdf_withDensity_ofReal_eq_integral` gives the course's form, the distribution function `x ↦ ∫_{(-∞, x]} f` ([CDF.lean](../../MathlibExt/Probability/Density/CDF.lean)) | Mathlib and Added |
| 28 | Proposition (Fonction de répartition d'une variable aléatoire à densité) | (1) `MathlibExt.Probability.CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero` ([CdfContinuityPoints.lean](../../MathlibExt/Probability/CdfContinuityPoints.lean)), with `Real.volume_singleton` for the absence of atoms; (2) `ProbabilityTheory.hasDerivAt_cdf_withDensity_ofReal`; (3) `ProbabilityTheory.eq_withDensity_deriv_cdf`, for a distribution function that is continuous and differentiable outside a countable set, which covers the course's "continuous everywhere and piecewise differentiable" ([CDF.lean](../../MathlibExt/Probability/Density/CDF.lean), [test](../../MathlibExtTest/Probability/Density/CDF.lean)) | Root and Added |

## Probabilités II

### Moments d'une variable aléatoire à densité

| Id | Course statement | Lean | Disposition |
|---|---|---|---|
| 29 | Definition (Espérance d'une variable aléatoire à densité) | `MeasureTheory.integral_map`, `integral_withDensity_eq_integral_toReal_smul`, `MeasureTheory.integrable_withDensity_iff_integrable_smul'` | Mathlib |
| 30 | Proposition (Propriétés de base) | `MeasureTheory.integral_add`, `MeasureTheory.integral_const_mul`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.integrable_norm_iff`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.integral_nonneg`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.integral_mono` | Mathlib |
| 31 | Definition (Variance) | `ProbabilityTheory.variance` (written `Var[X; P]`), `ProbabilityTheory.variance_eq_integral`, `ProbabilityTheory.variance_eq_sub`, `MeasureTheory.memLp_two_iff_integrable_sq` | Mathlib |
| 32 | Proposition (Propriétés) | `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.const_mul`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le` | Mathlib |
| 33 | Definition (Covariance) | `ProbabilityTheory.covariance` (written `cov[X, Y; P]`), `MeasureTheory.MemLp.integrable_mul`; the correlation coefficient has no name and is written `cov[X, Y; P] / (√Var[X; P] * √Var[Y; P])` | Mathlib |
| 34 | Proposition (Inégalité de Cauchy-Schwarz) | `MeasureTheory.norm_integral_le_integral_norm` and `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg` with exponents `2` and `2` (the inequalities); `MeasureTheory.abs_integral_mul_eq_sqrt_iff`, the equality case `\|E(XY)\| = √(E(X²) E(Y²))` if and only if `X` and `Y` are almost surely proportional ([L2Space.lean](../../MathlibExt/MeasureTheory/Function/L2Space.lean)). The course attaches the equality case to the whole chain; equality in `E\|XY\| ≤ √(E(X²) E(Y²))` alone only makes `\|X\|` and `\|Y\|` proportional | Mathlib and Added |
| 35 | Proposition (Espérance de g(X)) | `MeasureTheory.integral_map`, `MeasureTheory.integrable_map_measure`, `integral_withDensity_eq_integral_toReal_smul`, `MeasureTheory.integrable_withDensity_iff_integrable_smul'` | Mathlib |

### Vecteurs aléatoires à densité

| Id | Course statement | Lean | Disposition |
|---|---|---|---|
| 36 | Definition (Vecteur aléatoire à densité) | `MeasureTheory.HasPDF` | Mathlib |
| 37 | Proposition (Fonction d'un vecteur aléatoire) | as for id 35 | Mathlib |
| 38 | Proposition (Densités marginales) | `MeasureTheory.Measure.fst_withDensity_prod`, `MeasureTheory.Measure.snd_withDensity_prod`, for densities with respect to a product of s-finite measures ([ConditionalDensity.lean](../../MathlibExt/Probability/Density/ConditionalDensity.lean)); the course's form for random variables follows in one step with `MeasureTheory.Measure.fst_map_prodMk₀` ([test](../../MathlibExtTest/Probability/Density/ConditionalDensity.lean)) | Added |
| 39 | Definition (Vecteur espérance et covariance) | the mean vector is the Bochner integral `∫ ω, X ω ∂P`, coordinate by coordinate `fun i ↦ ∫ ω, X i ω ∂P`; the covariance matrix is `MathlibExt.Probability.Finance.PortfolioVariance.covMatrix` ([CovarianceMatrix.lean](../../MathlibExt/Probability/Statistics/CovarianceMatrix.lean)) | Root |
| 40 | Proposition (Matrice de covariance) | `ProbabilityTheory.posSemidef_covariance_matrix`, with `MathlibExt.Probability.Finance.PortfolioVariance.portfolio_variance_eq_dotProduct_mulVec` for `vᵀ C v = Var(∑ vᵢ Xᵢ)` ([CovarianceMatrix.lean](../../MathlibExt/Probability/Statistics/CovarianceMatrix.lean)) | Root |

### Variables aléatoires indépendantes

| Id | Course statement | Lean | Disposition |
|---|---|---|---|
| 41 | Definition (Vecteurs aléatoires indépendants) | `ProbabilityTheory.IndepFun` | Mathlib |
| 42 | Proposition (Caractérisation de l'indépendance) | `ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map` with `MeasureTheory.prod_withDensity`: the product of the laws with densities `f_X` and `f_Y` has density `f_X(x) f_Y(y)`. Unlike `MeasureTheory.pdf.indepFun_iff_pdf_prod_eq_pdf_mul_pdf`, this assumes no density for the pair, as the course does | Mathlib |
| 43 | Proposition (Fonctions de vecteurs aléatoires indépendants) | `ProbabilityTheory.IndepFun.comp`, `ProbabilityTheory.IndepFun.integrable_mul`, `ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral` | Mathlib |
| 44 | Corollary (Covariance de variables aléatoires indépendantes) | `ProbabilityTheory.IndepFun.covariance_eq_zero`; the correlation coefficient is then `0` | Mathlib |

### Identification de densité

| Id | Course statement | Lean | Disposition |
|---|---|---|---|
| 45 | Proposition (Méthode de la fonction muette) | none | Not formalized |

## Probabilités III

### Preliminaries

| Id | Course statement | Lean | Disposition |
|---|---|---|---|
| 46 | Definition (Espace L¹) | `MeasureTheory.MemLp` with exponent `1`, equivalently `MeasureTheory.Integrable` | Mathlib |
| 47 | Definition (Espace L²) | `MeasureTheory.MemLp` with exponent `2` | Mathlib |
| 48 | Proposition (Espérance de g(X) (cas général)) | `MeasureTheory.integral_map`, `MeasureTheory.integrable_map_measure` | Mathlib |
| 49 | Theorem (Théorème de Fubini (pour les probabilités)) | `MeasureTheory.Measure.prod_prod`, `MeasureTheory.Measure.prod_eq`, `MeasureTheory.lintegral_prod`, `MeasureTheory.lintegral_prod_symm`, `MeasureTheory.integral_prod`, `MeasureTheory.integral_prod_symm` | Mathlib |
| 50 | Proposition (Indépendance d'un couple de variables aléatoires) | `ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map` | Mathlib |

### Lois conditionnelles

The course's conditional law `P_{Y | X = x}` is Mathlib's Markov kernel
`ProbabilityTheory.condDistrib Y X P`, unique for almost every `x` with respect to the law of `X`.

| Id | Course statement | Lean | Disposition |
|---|---|---|---|
| 51 | Proposition (Densité conditionnelle) | `ProbabilityTheory.condDensity`, `ProbabilityTheory.lintegral_condDensity` (a probability density where `0 < f_X(x) < ∞`), `ProbabilityTheory.condDistrib_ae_eq_withDensity_condDensity` (the conditional law has this density for almost every `x`) ([ConditionalDensity.lean](../../MathlibExt/Probability/Density/ConditionalDensity.lean)) | Added |
| 52 | Proposition (the expectation of `g(X, Y)` from the conditional density) | `ProbabilityTheory.lintegral_comp_eq_lintegral_condDensity` (nonnegative `g`) and `ProbabilityTheory.integral_comp_eq_integral_condDensity` (`g(X, Y)` integrable), for a joint density with respect to a product of s-finite measures on any measurable spaces ([ConditionalDensity.lean](../../MathlibExt/Probability/Density/ConditionalDensity.lean)); the formula for `P(X ∈ B₁, Y ∈ B₂)` is the case of the indicator of `B₁ × B₂` ([test](../../MathlibExtTest/Probability/Density/ConditionalDensity.lean)) | Added |
| 53 | Theorem (Fubini conditionnel) | `ProbabilityTheory.compProd_map_condDistrib` with `MeasureTheory.Measure.compProd_apply_prod` (existence and the formula on rectangles), `ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd` with `MeasureTheory.Measure.ext_prod` (uniqueness), `MeasureTheory.Measure.integral_compProd` (the expectation of `g(X, Y)`) | Mathlib |
| 54 | Proposition (Formule de balayage conditionnel) | `ProbabilityTheory.condDistrib_comp_map` (`P_Y = ∫ P_{Y \| X = x} P_X(dx)`); the discrete case is `ProbabilityTheory.measure_eq_tsum_cond_mul` for the events `{X = x}` ([test](../../MathlibExtTest/Probability/ConditionalProbability.lean)); the density case is `ProbabilityTheory.ae_lintegral_eq_lintegral_condDensity_mul`, for almost every `y`; Bayes' formula for densities is `ProbabilityTheory.condDensity_mul_lintegral` divided by `f_Y(y)` ([ConditionalDensity.lean](../../MathlibExt/Probability/Density/ConditionalDensity.lean)) | Mathlib and Added |
| 55 | Proposition (Critère d'indépendance) | `ProbabilityTheory.condDistrib_ae_eq_const_of_indepFun` and `ProbabilityTheory.indepFun_hasLaw_of_condDistrib_ae_eq_const` ([RandomDesign.lean](../../MathlibExt/Probability/Statistics/LinearModel/RandomDesign.lean)); the density case is `ProbabilityTheory.indepFun_iff_ae_withDensity_condDensity_eq`, and in the course's form `ProbabilityTheory.indepFun_iff_exists_condDensity_ae_eq` ([ConditionalDensity.lean](../../MathlibExt/Probability/Density/ConditionalDensity.lean)) | Root and Added |

### Espérance conditionnelle

| Id | Course statement | Lean | Disposition |
|---|---|---|---|
| 56 | Definition (Espérance conditionnelle) | `MeasureTheory.condExp` (written `P[Y \| mΩ]`) and `ProbabilityTheory.condExp_ae_eq_integral_condDistrib'`: for integrable real `Y`, `E(Y \| X) = ψ(X)` almost surely, with `ψ(x) = ∫ y P_{Y \| X = x}(dy)` | Mathlib |
| 57 | Definition (Espérance conditionelle d'une fonction de variables aléatoires) | `ProbabilityTheory.condExp_prod_ae_eq_integral_condDistrib` (integrable `g`); `ProbabilityTheory.condLExp_prod_ae_eq_lintegral_condDistrib` (nonnegative `g`, with the conditional Lebesgue expectation `MeasureTheory.condLExp` and no integrability) ([CondDistrib.lean](../../MathlibExt/Probability/Kernel/CondDistrib.lean)) | Mathlib and Added |
| 58 | Theorem (Espérance totale) | `MeasureTheory.integral_condExp`, `MeasureTheory.integrable_condExp` | Mathlib |
| 59 | Proposition (Transfert conditionnel) | `ProbabilityTheory.ae_condDistrib_eq_map_condDistrib`: given `X = x`, `g(X, Y)` has the law of `g(x, Y')` with `Y'` drawn from `P_{Y \| X = x}` ([CondDistrib.lean](../../MathlibExt/Probability/Kernel/CondDistrib.lean)); the course's expectation form follows in one step with `MeasureTheory.integral_map` ([test](../../MathlibExtTest/Probability/Kernel/CondDistrib.lean)); the independent case is `ProbabilityTheory.ae_condDistrib_eq_map_of_indepFun` ([RandomDesign.lean](../../MathlibExt/Probability/Statistics/LinearModel/RandomDesign.lean)) | Root and Added |

## Probabilités IV

### Préambule

| Id | Course statement | Lean | Disposition |
|---|---|---|---|
| 60 | Definition (Espace Lᵖ) | `MeasureTheory.MemLp` | Mathlib |
| 61 | Proposition (Inclusion) | `MeasureTheory.MemLp.mono_exponent` | Mathlib |
| 62 | Theorem (Inégalité de Markov) | `MeasureTheory.mul_meas_ge_le_integral_of_nonneg` applied to `\|X\|ᵖ` and `aᵖ`, for `a > 0` (see [Corrections](#corrections-to-the-course)) | Mathlib |
| 63 | Corollary (Inégalité de Bienaymé-Chebyshev) | `ProbabilityTheory.meas_ge_le_variance_div_sq`, for `a > 0`; it bounds `P(\|X - E X\| ≥ a)`, which contains the course's event `\|X - E X\| > a` (see [Corrections](#corrections-to-the-course)) | Mathlib |

### Suites de variables indépendantes

| Id | Course statement | Lean | Disposition |
|---|---|---|---|
| 64 | Theorem (Mesure produit sur un espace de dimension infinie) | `MeasureTheory.Measure.infinitePi`, `MeasureTheory.Measure.infinitePi_pi`, `MeasureTheory.Measure.eq_infinitePi` | Mathlib |
| 65 | Definition (Suites de variables aléatoires indépendantes) | `ProbabilityTheory.iIndepFun` | Mathlib |
| 66 | Proposition (Conséquences) | `ProbabilityTheory.iIndepFun.precomp` (subsequences), `ProbabilityTheory.iIndepFun.comp` (Borel functions), `ProbabilityTheory.iIndep_biSup_of_pairwise_disjoint` (disjoint blocks of σ-algebras, [Blocks.lean](../../MathlibExt/Probability/Independence/Blocks.lean)); the course's statement for vectors built from disjoint blocks follows, since the σ-algebra of a block vector is the supremum of those of its coordinates ([test](../../MathlibExtTest/Probability/Independence/Blocks.lean)) | Mathlib and Added |
| 67 | Lemma (Borel-Cantelli) | `MeasureTheory.measure_limsup_atTop_eq_zero`, `ProbabilityTheory.measure_limsup_eq_one` | Mathlib |

### Convergences et loi des grands nombres

| Id | Course statement | Lean | Disposition |
|---|---|---|---|
| 68 | Definition (Modes de convergences) | `MeasureTheory.ae`, `MeasureTheory.TendstoInMeasure`, `MeasureTheory.MemLp`, `MeasureTheory.eLpNorm` | Mathlib |
| 69 | Proposition (p.s. / L¹ ⇒ en proba) | `MeasureTheory.tendstoInMeasure_of_tendsto_ae`, `MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm` | Mathlib |
| 70 | Proposition (Cas borné) | `MeasureTheory.tendsto_integral_norm_sub_of_bounded_convergence` (convergence in probability implies `L¹` convergence under a uniform bound) ([BoundedConvergence.lean](../../MathlibExt/MeasureTheory/Function/BoundedConvergence.lean)) and `MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm` (the converse) | Mathlib and Root |
| 71 | Proposition (Existence d'une sous-suite convergente) | `MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae` | Mathlib |
| 72 | Proposition (Continuité) | `Filter.Tendsto.comp` with `Continuous.tendsto`, pointwise (almost surely); `MeasureTheory.TendstoInMeasure.continuous_comp` (in probability) ([ConvergenceInProbability.lean](../../MathlibExt/Probability/ConvergenceInProbability.lean)) | Mathlib and Added |
| 73 | Theorem (Loi des grands nombres cas L²) | `ProbabilityTheory.strong_law_ae_real` (almost surely), `ProbabilityTheory.strong_law_Lp` with exponents `1` and `2` (in `L¹` and `L²`), `MeasureTheory.tendstoInMeasure_of_tendsto_ae` (in probability); these assume only pairwise independence | Mathlib |
| 74 | Theorem (Loi des grands nombres cas L¹) | `ProbabilityTheory.strong_law_ae_real`, `ProbabilityTheory.strong_law_Lp` with exponent `1` | Mathlib |

### Convergence en loi et théorème central limite

| Id | Course statement | Lean | Disposition |
|---|---|---|---|
| 75 | Definition (Convergence en loi) | `MeasureTheory.TendstoInDistribution` | Mathlib |
| 76 | Proposition (En proba ⇒ en loi) | `MeasureTheory.TendstoInMeasure.tendstoInDistribution` | Mathlib |
| 77 | Proposition (Convergence en loi et fonction de répartition) | the direct implication is `MeasureTheory.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto` applied to `(-∞, x]`, whose frontier is null at a continuity point of `F_X` (`MathlibExt.Probability.CdfContinuityPoints.cdf_continuousAt_frontier_Iic_null`); the converse is not formalized | Partial |
| 78 | Corollary (Cas où X admet une densité) | `MeasureTheory.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto` applied to `(a, b]`, whose frontier `{a, b}` is null for a law with a density | Mathlib |
| 79 | Theorem (central limite (TCL)) | `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub`, whose limit is `N(0, σ²)`; the course's division by `σ` follows by `MeasureTheory.TendstoInDistribution.continuous_comp` with `x ↦ x / σ` | Mathlib |
| 80 | Theorem (central limite multi-dimensionnel) | `ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub` and `ProbabilityTheory.exists_tendstoInDistribution_sqrt_smul_mean_sub` ([MultivariateCLT.lean](../../MathlibExt/Probability/Statistics/MultivariateCLT.lean)) | Root |
| 81 | Definition (Fonction caractéristique) | `MeasureTheory.charFun` | Mathlib |
| 82 | Proposition (Propriétés de la fonction caractéristique) | `MeasureTheory.norm_charFun_le_one`, `MeasureTheory.continuous_charFun`, `MeasureTheory.charFun_zero`, `MeasureTheory.charFun_neg` | Mathlib |
| 83 | Proposition (Transformation linéaire) | `MeasureTheory.charFun_map_add_const` covers the translation by `a`; the image by a matrix `A` is not formalized | Partial |
| 84 | Theorem (Caractérisation) | `MeasureTheory.Measure.ext_of_charFun` | Mathlib |
| 85 | Corollary (Corollaire) | `ProbabilityTheory.iIndepFun_iff_charFun_pi` | Mathlib |
| 86 | Proposition (Somme) | `ProbabilityTheory.IndepFun.charFun_map_add_eq_mul` | Mathlib |
| 87 | Proposition (Fonction caractéristique et moments) | `MeasureTheory.contDiff_charFun`, `MeasureTheory.iteratedFDeriv_charFun` | Mathlib |
| 88 | Definition (Vecteur Gaussien (cas général)) | `ProbabilityTheory.IsGaussian` | Mathlib |
| 89 | Theorem (Cas gaussien) | `ProbabilityTheory.isGaussian_iff_gaussian_charFun` and `ProbabilityTheory.gaussian_charFun_congr`, with the covariance as a bilinear form; in coordinates, `ProbabilityTheory.multivariateGaussian` with `ProbabilityTheory.charFun_multivariateGaussian` and `ProbabilityTheory.covariance_eval_multivariateGaussian` give the matrix form | Mathlib |
| 90 | Theorem (de Lévy) | `MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_charFun` (part 1); `MathlibExt.Probability.LevyContinuityWanted.levy_continuity_of_charFun` on `ℝᵈ` (part 2) ([LevyContinuity.lean](../../MathlibExt/Probability/LevyContinuity.lean)) | Mathlib and Root |

## Probabilités V

The ids of this chapter follow the course's order: the bijective case of the inversion method
(92), the generalized inverse (93), the inversion method (94), the uniform law (95), its stability
under conditioning (96), the uniform law on the subgraph of a density (97), Box-Muller (98),
importance sampling (99), the optimal density (100), and the properties of the generalized inverse
proved in the appendix (101).

| Id | Course statement | Lean | Disposition |
|---|---|---|---|
| 92 | Méthode d'inversion, "Cas où F_X est bijective" | `ProbabilityTheory.map_volume_restrict_Icc_eq_of_cdf_inverse` (`G(U)` has the law whose cdf is `F`, for the inverse `G` of a cdf `F` that maps an open set bijectively onto `(0, 1)`, with `ProbabilityTheory.eqOn_cdfQuantile_of_cdf_inverse`: `G` is the quantile function on `(0, 1)`); `F(X)` uniform follows from `ProbabilityTheory.map_cdf_eq_volume_restrict_Icc` and `ProbabilityTheory.continuous_cdf_of_Ioo_subset_range` ([Quantile.lean](../../MathlibExt/Probability/Quantile.lean), [test](../../MathlibExtTest/Probability/Quantile.lean), with the exponential law) | Added |
| 93 | Méthode d'inversion, "Réciproque généralisée" | `ProbabilityTheory.cdfQuantile`, equal to `inf {x \| u ≤ F(x)}` on `(0, 1)` and to `0` elsewhere ([Quantile.lean](../../MathlibExt/Probability/Quantile.lean)) | Root |
| 94 | Méthode d'inversion, "Méthode d'inversion" | `ProbabilityTheory.map_cdfQuantile_restrict_Icc`; for a random variable, with `ProbabilityTheory.HasLaw.comp` | Root |
| 95 | Méthode de rejet, "Loi uniforme sur un borélien" | `MeasureTheory.pdf.IsUniform` | Mathlib |
| 96 | Méthode de rejet, "Stabilité par conditionnement" | `MeasureTheory.pdf.IsUniform.cond_preimage` ([UniformRegion.lean](../../MathlibExt/Probability/Distributions/UniformRegion.lean)) | Added |
| 97 | Méthode de rejet, "Loi uniforme sur le sous-graphe d'une densité" | `MeasureTheory.pdf.isUniform_regionBetween`, uniform on the open region `{0 < y < f(x)}`, which differs from the course's `{0 ≤ y ≤ f(x)}` by a null set ([UniformRegion.lean](../../MathlibExt/Probability/Distributions/UniformRegion.lean)) | Added |
| 98 | Box-Muller | `ProbabilityTheory.hasLaw_boxMuller`, `ProbabilityTheory.map_boxMuller` ([BoxMuller.lean](../../MathlibExt/Probability/Distributions/BoxMuller.lean)); the course's form, two independent `N(0, 1)`, follows by projecting on the coordinates ([test](../../MathlibExtTest/Probability/Distributions/BoxMuller.lean)) | Added |
| 99 | Echantillonnage d'importance | `MathlibExt.Probability.ImportanceSampling.tendsto_importanceSampling`: the estimator `(1 / n) ∑ (f / g)(Xᵢ) h(Xᵢ)` converges almost surely to `∫ h f`, under the support condition `g > 0` where `h f ≠ 0` that the course leaves out (see [Corrections](#corrections-to-the-course)); the self-normalised estimator: `MathlibExt.Probability.ImportanceSampling.tendsto_importanceSampling_normalized` ([ImportanceSampling.lean](../../MathlibExt/Probability/ImportanceSampling.lean)) | Added |
| 100 | Echantillonnage d'importance, "Densité optimale" | `MathlibExt.Probability.ImportanceSampling.variance_estimator_optimal_le` (for every sample size), from `MathlibExt.Probability.ImportanceSampling.isMinOn_variance_optimalDensity` and `MathlibExt.Probability.ImportanceSampling.variance_importanceSampling_estimator` ([ImportanceSampling.lean](../../MathlibExt/Probability/ImportanceSampling.lean)) | Added |
| 101 | Annexe, "Preuve de la méthode d'inversion" | `ProbabilityTheory.cdfQuantile_monoOn` (monotone); `ProbabilityTheory.cdfQuantile_le_iff` (`F(x) ≥ u ⇔ x ≥ F⁻(u)`, and `F⁻(F(x)) ≤ x` for `F(x) ∈ (0, 1)`); `ProbabilityTheory.cdfQuantile_mem` (`F(F⁻(u)) ≥ u`); `ProbabilityTheory.cdf_cdfQuantile_eq_of_mem_range` (equality on the range of `F`) ([Quantile.lean](../../MathlibExt/Probability/Quantile.lean)) | Root and Added |

## Corrections to the course

Three statements are false as written.

- **Markov's inequality** (id 62) is stated for every `a ∈ ℝ*`. For `a < 0` it fails: with `p = 1`,
  `a = -1` and `X = 0`, the left side `P(|X| ≥ -1)` is `1` and the right side `E|X| / (-1)` is `0`.
  `MeasureTheory.mul_meas_ge_le_integral_of_nonneg` proves `ε P(ε ≤ Z) ≤ E(Z)` for `Z ≥ 0`, which
  gives the inequality for `a > 0`.
- **The Bienaymé-Chebyshev inequality** (id 63) does not quantify `a`. For `a < 0` it fails: with
  `X = 0` and `a = -1`, the left side is `1` and the right side `0`.
  `ProbabilityTheory.meas_ge_le_variance_div_sq` proves it for `a > 0`.
- **Importance sampling** (id 99): the course says that the instrumental density `g` can be chosen
  without restriction. The identity `E_f[h(X)] = ∫ h (f / g) g` and the limit of the estimator need
  `g > 0` almost everywhere where `h f ≠ 0`. For `f` the indicator of `[0, 1]`, `g` the indicator of
  `[2, 3]` and `h = 1`, the estimator's limit `E_g[(f / g) h]` is `0` while `E_f[h] = 1`; only values
  of `f / g` where `g > 0` enter, so this does not come from a convention for `x / 0`. The
  counterexample is checked in
  [MathlibExtTest/Probability/ImportanceSampling.lean](../../MathlibExtTest/Probability/ImportanceSampling.lean),
  and every declaration of [ImportanceSampling.lean](../../MathlibExt/Probability/ImportanceSampling.lean)
  assumes the support condition.

One sign is misprinted. Poincaré's formula (id 5) ends with `(-1)^n P(A₁ ∩ ... ∩ Aₙ)`, where the
sign is `(-1)^(n+1)`: for `n = 2` the printed formula gives `P(A₁) + P(A₂) + P(A₁ ∩ A₂)`.
`MeasureTheory.measureReal_biUnion_eq_sum_powerset` has the sign `(-1)^(|u| + 1)` for the
intersection over a nonempty set `u` of indices.

Three statements leave a hypothesis implicit.

- **The conditional density** (id 51) needs `f_X(x) < ∞` as well as `f_X(x) > 0`: changing the joint
  density on a null line can make `f_X(x) = ∞` at one point, where the ratio is `0` and is not a
  density. `ProbabilityTheory.lintegral_condDensity` assumes `0 < f_X(x) < ∞`, and
  `ProbabilityTheory.condDistrib_ae_eq_withDensity_condDensity` holds for almost every `x`, where
  both bounds hold.
- **`F⁻(F(x)) ≤ x`** (id 101) is written for every `x`, but `F⁻` is defined on `(0, 1)` only, so
  `F(x)` must lie in `(0, 1)`. With `ProbabilityTheory.cdfQuantile`, which is `0` outside `(0, 1)`,
  the inequality is `ProbabilityTheory.cdfQuantile_le_iff` with `u = F(x) ∈ (0, 1)`.
- **The optimal instrumental density** (id 100) `g* = |h| f / ∫ |h| f` needs `0 < ∫ |h| f < ∞`.
  `MathlibExt.Probability.ImportanceSampling.isMinOn_variance_optimalDensity` assumes `h f`
  integrable and `∫ |h f| > 0`; when `∫ |h f| = 0`, `optimalDensity` is the zero function, which is
  not a density.

## Provenance

These declarations and tests come from a standalone formalization of the course that lived in
`Atlas/CDISProbability/`; the
[migration record](../provenance/cdis-probability-migration.md) gives its archive revision and the
destination of each of its files and declarations.
