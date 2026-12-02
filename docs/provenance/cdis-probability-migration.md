# Migration of `Atlas/CDISProbability`

Part of [#5408](https://github.com/facebookresearch/atlas-lean/issues/5408).

`Atlas/CDISProbability/` was a standalone Lake project (Lean and Mathlib v4.34.0, module prefix
`Code`, namespace `CDIS`) formalizing the probability chapters of CDIS, the Mines Paris course
*Calcul Différentiel, Intégral et Stochastique* by Sébastien Boisgérault, Thomas Romary, Emilie
Chautru and Pauline Bernard ([boisgera/CDIS](https://github.com/boisgera/CDIS) at commit
`afa15a2`). Its results that are new and reusable now live in `MathlibExt`, on the root
toolchain, with tests in `MathlibExtTest`; results already stated in Mathlib or in the root
libraries map to those declarations; and the reading guide
[docs/teaching/cdis-probability.md](../teaching/cdis-probability.md), which replaces the
development's roadmap and source maps, names for each course statement the declaration that
proves it, or the declarations it follows from and how, and lists the course's corrections.

## Archive

The development is no longer in the repository tree. Its last version is archived at revision
[`58bec24aac8a2424ce558edca81652a2ccb07fd0`](https://github.com/facebookresearch/atlas-lean/tree/58bec24aac8a2424ce558edca81652a2ccb07fd0/Atlas/CDISProbability),
the commit that added it to `main` and the only commit of `main`'s first-parent history that
changed it. Every source path in this record is a path at that revision, relative to
`Atlas/CDISProbability/`.

## Destinations

| Module | Content | Source |
| --- | --- | --- |
| `MathlibExt/Probability/Quantile.lean` (extended) | the cdf at the quantile on its range, the probability integral transform for a continuous cdf, and the inversion method for a cdf that is a bijection onto `(0, 1)` | `Code/ChapterV/Inversion.lean` |
| `MathlibExt/Probability/ConvergenceInProbability.lean` (extended) | the continuous mapping theorem for convergence in probability | `Code/ChapterIV/Continuity.lean` |
| `MathlibExt/Probability/Independence/Blocks.lean` (extended) | independence of the σ-algebras of disjoint blocks (a private lemma of `MathlibExt/Probability/RandomWalkFDD.lean` made public) | `Code/ChapterIV/Independence.lean` |
| `MathlibExt/MeasureTheory/Function/L2Space.lean` (new) | equality in the Cauchy-Schwarz inequality for integrals | `Code/Bridges/ChapterII.lean` |
| `MathlibExt/Probability/ConditionalProbability.lean` (new) | the law of total probability for a countable partition | `Code/ChapterIII/ConditionalLaws.lean` |
| `MathlibExt/Probability/Kernel/CondDistrib.lean` (new) | conditional transfer, and the conditional Lebesgue expectation of a function of a pair | `Code/ChapterIII/ConditionalLaws.lean` |
| `MathlibExt/Probability/Density/CDF.lean` (new) | the law with a probability density is a probability measure; its distribution function, the derivative, and the converse | `Code/ChapterI/DensityCDF.lean` |
| `MathlibExt/Probability/Density/ConditionalDensity.lean` (new) | marginal and conditional densities, the expectation and sweeping formulas, and the independence criterion | `Code/ChapterIII/Densities.lean` |
| `MathlibExt/Probability/Distributions/BoxMuller.lean` (new) | the Box-Muller transform | `Code/ChapterV/BoxMuller.lean` |
| `MathlibExt/Probability/Distributions/UniformRegion.lean` (new) | uniform laws under conditioning and on the region under a density | `Code/ChapterV/Rejection.lean` |
| `MathlibExt/Probability/ImportanceSampling.lean` (new) | the plain and self-normalised estimators and the optimal instrumental density | `Code/ChapterV/ImportanceSampling.lean` |

Each of these has a test module at the mirrored path under `MathlibExtTest`. The tests also
check the course's own form of the statements that follow from the new declarations.

## Files

The directory held 139 files: 10 ported, 6 covered, 104 mapped in the guide, 19 archived only. A
file is *ported* when part of it moved into `MathlibExt`, *covered* when existing declarations
replace all of it, *mapped in the guide* when the reading guide takes over its content, and
*archived only* when it served the standalone project and has no successor.

| File | Disposition | Destination or reason |
| --- | --- | --- |
| `Code.lean` | Archived only | import file of the standalone `Code` library; the root libraries build every module of their folders |
| `Code/Bridges/ChapterI.lean` | Covered | covered by Mathlib and the root libraries |
| `Code/Bridges/ChapterII.lean` | Ported | equality case of Cauchy-Schwarz to `MathlibExt/MeasureTheory/Function/L2Space.lean`; the rest covered by Mathlib |
| `Code/Bridges/ChapterIII.lean` | Covered | covered by Mathlib |
| `Code/Bridges/ChapterIV.lean` | Covered | covered by Mathlib and the root libraries, except that Lévy's theorem is kept on `ℝᵈ` only; the counterexamples are course corrections in the guide |
| `Code/ChapterI/DensityCDF.lean` | Ported | `MathlibExt/Probability/Density/CDF.lean`; continuity of the distribution function covered by `MathlibExt/Probability/CdfContinuityPoints.lean` |
| `Code/ChapterII/CovarianceMatrix.lean` | Covered | covered by `MathlibExt/Probability/Statistics/CovarianceMatrix.lean` |
| `Code/ChapterIII/ConditionalLaws.lean` | Ported | `MathlibExt/Probability/Kernel/CondDistrib.lean` and `MathlibExt/Probability/ConditionalProbability.lean`; the rest covered by Mathlib and `MathlibExt/Probability/Statistics/LinearModel/RandomDesign.lean` |
| `Code/ChapterIII/Densities.lean` | Ported | `MathlibExt/Probability/Density/ConditionalDensity.lean`; the course forms that follow from it in `MathlibExtTest/Probability/Density/ConditionalDensity.lean` |
| `Code/ChapterIV/Continuity.lean` | Ported | `MathlibExt/Probability/ConvergenceInProbability.lean` |
| `Code/ChapterIV/Gaussian.lean` | Covered | covered by Mathlib and `MathlibExt/Probability/Statistics/CovarianceMatrix.lean` |
| `Code/ChapterIV/Independence.lean` | Ported | `MathlibExt/Probability/Independence/Blocks.lean`; the course statement follows from it in `MathlibExtTest/Probability/Independence/Blocks.lean` |
| `Code/ChapterIV/MultiCLT.lean` | Covered | covered by Mathlib and `MathlibExt/Probability/Statistics/MultivariateCLT.lean` |
| `Code/ChapterV/BoxMuller.lean` | Ported | `MathlibExt/Probability/Distributions/BoxMuller.lean` |
| `Code/ChapterV/ImportanceSampling.lean` | Ported | `MathlibExt/Probability/ImportanceSampling.lean`, generalized from Lebesgue measure on `ℝ` to any measure, and one helper to `MathlibExt/Probability/Density/CDF.lean` |
| `Code/ChapterV/Inversion.lean` | Ported | `MathlibExt/Probability/Quantile.lean` (four results, with the bijective case); the generalized inverse and its properties covered by it |
| `Code/ChapterV/Rejection.lean` | Ported | `MathlibExt/Probability/Distributions/UniformRegion.lean` |
| `NOTICE.md` | Mapped in the guide | the credit and licence notice is in the reading guide's "Credit and licence" section |
| `README.md` | Mapped in the guide | replaced by the reading guide (main results, corrections) and this record |
| `Verify.lean` | Archived only | import file of the standalone `Verify` library |
| `Verify/Axioms.lean` | Archived only | axiom audit of the `Code` library; the root build's compiled-environment policy (`scripts/check_axioms.sh`) checks the ported declarations |
| `Verify/RoadmapNames.lean` | Archived only | check that the roadmap's Lean names resolve; the roadmap is replaced by the reading guide |
| `lake-manifest.json` | Archived only | pinned dependencies of the standalone Lake project |
| `lakefile.toml` | Archived only | configuration of the standalone Lake project on Lean and Mathlib v4.34.0 |
| `lean-toolchain` | Archived only | Lean version of the standalone Lake project (v4.34.0) |
| `roadmap/README.md` | Archived only | folder index of the roadmap; the reading guide's headings replace it |
| `roadmap/chapter-i/README.md` | Archived only | folder index of the roadmap; the reading guide's headings replace it |
| `roadmap/chapter-i/probabilites-des-evenements/README.md` | Archived only | folder index of the roadmap; the reading guide's headings replace it |
| `roadmap/chapter-i/probabilites-des-evenements/s002.md` | Mapped in the guide | entry for id 2 |
| `roadmap/chapter-i/probabilites-des-evenements/s003.md` | Mapped in the guide | entry for id 3 |
| `roadmap/chapter-i/probabilites-des-evenements/s004.md` | Mapped in the guide | entry for id 4 |
| `roadmap/chapter-i/probabilites-des-evenements/s005.md` | Mapped in the guide | entry for id 5 |
| `roadmap/chapter-i/probabilites-des-evenements/s006.md` | Mapped in the guide | entry for id 6 |
| `roadmap/chapter-i/probabilites-des-evenements/s007.md` | Mapped in the guide | entry for id 7 |
| `roadmap/chapter-i/probabilites-des-evenements/s008.md` | Mapped in the guide | entry for id 8 |
| `roadmap/chapter-i/probabilites-des-evenements/s009.md` | Mapped in the guide | entry for id 9 |
| `roadmap/chapter-i/probabilites-des-evenements/s010.md` | Mapped in the guide | entry for id 10 |
| `roadmap/chapter-i/probabilites-des-evenements/s011.md` | Mapped in the guide | entry for id 11 |
| `roadmap/chapter-i/probabilites-des-evenements/s012.md` | Mapped in the guide | entry for id 12 |
| `roadmap/chapter-i/probabilites-des-evenements/s013.md` | Mapped in the guide | entry for id 13 |
| `roadmap/chapter-i/probabilites-des-evenements/s014.md` | Mapped in the guide | entry for id 14 |
| `roadmap/chapter-i/variables-aleatoires/README.md` | Archived only | folder index of the roadmap; the reading guide's headings replace it |
| `roadmap/chapter-i/variables-aleatoires/s015.md` | Mapped in the guide | entry for id 15 |
| `roadmap/chapter-i/variables-aleatoires/s016.md` | Mapped in the guide | entry for id 16 |
| `roadmap/chapter-i/variables-aleatoires/s017.md` | Mapped in the guide | entry for id 17 |
| `roadmap/chapter-i/variables-aleatoires/s018.md` | Mapped in the guide | entry for id 18 |
| `roadmap/chapter-i/variables-aleatoires/s019.md` | Mapped in the guide | entry for id 19 |
| `roadmap/chapter-i/variables-aleatoires/s020.md` | Mapped in the guide | entry for id 20 |
| `roadmap/chapter-i/variables-aleatoires/s021.md` | Mapped in the guide | entry for id 21 |
| `roadmap/chapter-i/variables-aleatoires/s022.md` | Mapped in the guide | entry for id 22 |
| `roadmap/chapter-i/variables-aleatoires/s023.md` | Mapped in the guide | entry for id 23 |
| `roadmap/chapter-i/variables-aleatoires/s024.md` | Mapped in the guide | entry for id 24 |
| `roadmap/chapter-i/variables-aleatoires/s025.md` | Mapped in the guide | entry for id 25 |
| `roadmap/chapter-i/variables-aleatoires/s026.md` | Mapped in the guide | entry for id 26 |
| `roadmap/chapter-i/variables-aleatoires/s027.md` | Mapped in the guide | entry for id 27 |
| `roadmap/chapter-i/variables-aleatoires/s028.md` | Mapped in the guide | entry for id 28 |
| `roadmap/chapter-ii/README.md` | Archived only | folder index of the roadmap; the reading guide's headings replace it |
| `roadmap/chapter-ii/s029.md` | Mapped in the guide | entry for id 29 |
| `roadmap/chapter-ii/s030.md` | Mapped in the guide | entry for id 30 |
| `roadmap/chapter-ii/s031.md` | Mapped in the guide | entry for id 31 |
| `roadmap/chapter-ii/s032.md` | Mapped in the guide | entry for id 32 |
| `roadmap/chapter-ii/s033.md` | Mapped in the guide | entry for id 33 |
| `roadmap/chapter-ii/s034.md` | Mapped in the guide | entry for id 34 |
| `roadmap/chapter-ii/s035.md` | Mapped in the guide | entry for id 35 |
| `roadmap/chapter-ii/s036.md` | Mapped in the guide | entry for id 36 |
| `roadmap/chapter-ii/s037.md` | Mapped in the guide | entry for id 37 |
| `roadmap/chapter-ii/s038.md` | Mapped in the guide | entry for id 38 |
| `roadmap/chapter-ii/s039.md` | Mapped in the guide | entry for id 39 |
| `roadmap/chapter-ii/s040.md` | Mapped in the guide | entry for id 40 |
| `roadmap/chapter-ii/s041.md` | Mapped in the guide | entry for id 41 |
| `roadmap/chapter-ii/s042.md` | Mapped in the guide | entry for id 42 |
| `roadmap/chapter-ii/s043.md` | Mapped in the guide | entry for id 43 |
| `roadmap/chapter-ii/s044.md` | Mapped in the guide | entry for id 44 |
| `roadmap/chapter-ii/s045.md` | Mapped in the guide | entry for id 45 |
| `roadmap/chapter-iii/README.md` | Archived only | folder index of the roadmap; the reading guide's headings replace it |
| `roadmap/chapter-iii/s046.md` | Mapped in the guide | entry for id 46 |
| `roadmap/chapter-iii/s047.md` | Mapped in the guide | entry for id 47 |
| `roadmap/chapter-iii/s048.md` | Mapped in the guide | entry for id 48 |
| `roadmap/chapter-iii/s049.md` | Mapped in the guide | entry for id 49 |
| `roadmap/chapter-iii/s050.md` | Mapped in the guide | entry for id 50 |
| `roadmap/chapter-iii/s051.md` | Mapped in the guide | entry for id 51 |
| `roadmap/chapter-iii/s052.md` | Mapped in the guide | entry for id 52 |
| `roadmap/chapter-iii/s053.md` | Mapped in the guide | entry for id 53 |
| `roadmap/chapter-iii/s054.md` | Mapped in the guide | entry for id 54 |
| `roadmap/chapter-iii/s055.md` | Mapped in the guide | entry for id 55 |
| `roadmap/chapter-iii/s056.md` | Mapped in the guide | entry for id 56 |
| `roadmap/chapter-iii/s057.md` | Mapped in the guide | entry for id 57 |
| `roadmap/chapter-iii/s058.md` | Mapped in the guide | entry for id 58 |
| `roadmap/chapter-iii/s059.md` | Mapped in the guide | entry for id 59 |
| `roadmap/chapter-iv/README.md` | Archived only | folder index of the roadmap; the reading guide's headings replace it |
| `roadmap/chapter-iv/convergence-en-loi-et-theoreme-central-l/README.md` | Archived only | folder index of the roadmap; the reading guide's headings replace it |
| `roadmap/chapter-iv/convergence-en-loi-et-theoreme-central-l/s075.md` | Mapped in the guide | entry for id 75 |
| `roadmap/chapter-iv/convergence-en-loi-et-theoreme-central-l/s076.md` | Mapped in the guide | entry for id 76 |
| `roadmap/chapter-iv/convergence-en-loi-et-theoreme-central-l/s077.md` | Mapped in the guide | entry for id 77 |
| `roadmap/chapter-iv/convergence-en-loi-et-theoreme-central-l/s078.md` | Mapped in the guide | entry for id 78 |
| `roadmap/chapter-iv/convergence-en-loi-et-theoreme-central-l/s079.md` | Mapped in the guide | entry for id 79 |
| `roadmap/chapter-iv/convergence-en-loi-et-theoreme-central-l/s080.md` | Mapped in the guide | entry for id 80 |
| `roadmap/chapter-iv/convergence-en-loi-et-theoreme-central-l/s081.md` | Mapped in the guide | entry for id 81 |
| `roadmap/chapter-iv/convergence-en-loi-et-theoreme-central-l/s082.md` | Mapped in the guide | entry for id 82 |
| `roadmap/chapter-iv/convergence-en-loi-et-theoreme-central-l/s083.md` | Mapped in the guide | entry for id 83 |
| `roadmap/chapter-iv/convergence-en-loi-et-theoreme-central-l/s084.md` | Mapped in the guide | entry for id 84 |
| `roadmap/chapter-iv/convergence-en-loi-et-theoreme-central-l/s085.md` | Mapped in the guide | entry for id 85 |
| `roadmap/chapter-iv/convergence-en-loi-et-theoreme-central-l/s086.md` | Mapped in the guide | entry for id 86 |
| `roadmap/chapter-iv/convergence-en-loi-et-theoreme-central-l/s087.md` | Mapped in the guide | entry for id 87 |
| `roadmap/chapter-iv/convergence-en-loi-et-theoreme-central-l/s088.md` | Mapped in the guide | entry for id 88 |
| `roadmap/chapter-iv/convergence-en-loi-et-theoreme-central-l/s089.md` | Mapped in the guide | entry for id 89 |
| `roadmap/chapter-iv/convergence-en-loi-et-theoreme-central-l/s090.md` | Mapped in the guide | entry for id 90 |
| `roadmap/chapter-iv/convergences-et-loi-des-grands-nombres/README.md` | Archived only | folder index of the roadmap; the reading guide's headings replace it |
| `roadmap/chapter-iv/convergences-et-loi-des-grands-nombres/s068.md` | Mapped in the guide | entry for id 68 |
| `roadmap/chapter-iv/convergences-et-loi-des-grands-nombres/s069.md` | Mapped in the guide | entry for id 69 |
| `roadmap/chapter-iv/convergences-et-loi-des-grands-nombres/s070.md` | Mapped in the guide | entry for id 70 |
| `roadmap/chapter-iv/convergences-et-loi-des-grands-nombres/s071.md` | Mapped in the guide | entry for id 71 |
| `roadmap/chapter-iv/convergences-et-loi-des-grands-nombres/s072.md` | Mapped in the guide | entry for id 72 |
| `roadmap/chapter-iv/convergences-et-loi-des-grands-nombres/s073.md` | Mapped in the guide | entry for id 73 |
| `roadmap/chapter-iv/convergences-et-loi-des-grands-nombres/s074.md` | Mapped in the guide | entry for id 74 |
| `roadmap/chapter-iv/preambule/README.md` | Archived only | folder index of the roadmap; the reading guide's headings replace it |
| `roadmap/chapter-iv/preambule/s060.md` | Mapped in the guide | entry for id 60 |
| `roadmap/chapter-iv/preambule/s061.md` | Mapped in the guide | entry for id 61 |
| `roadmap/chapter-iv/preambule/s062.md` | Mapped in the guide | entry for id 62 |
| `roadmap/chapter-iv/preambule/s063.md` | Mapped in the guide | entry for id 63 |
| `roadmap/chapter-iv/suites-de-variables-independantes/README.md` | Archived only | folder index of the roadmap; the reading guide's headings replace it |
| `roadmap/chapter-iv/suites-de-variables-independantes/s064.md` | Mapped in the guide | entry for id 64 |
| `roadmap/chapter-iv/suites-de-variables-independantes/s065.md` | Mapped in the guide | entry for id 65 |
| `roadmap/chapter-iv/suites-de-variables-independantes/s066.md` | Mapped in the guide | entry for id 66 |
| `roadmap/chapter-iv/suites-de-variables-independantes/s067.md` | Mapped in the guide | entry for id 67 |
| `roadmap/simulation/README.md` | Archived only | folder index of the roadmap; the reading guide's headings replace it |
| `roadmap/simulation/bijective-case.md` | Mapped in the guide | entry for id 92 |
| `roadmap/simulation/box-muller.md` | Mapped in the guide | entry for id 98 |
| `roadmap/simulation/generalized-inverse-properties.md` | Mapped in the guide | entry for id 101 |
| `roadmap/simulation/generalized-inverse.md` | Mapped in the guide | entry for id 93 |
| `roadmap/simulation/importance-sampling.md` | Mapped in the guide | entry for id 99 |
| `roadmap/simulation/inversion-method.md` | Mapped in the guide | entry for id 94 |
| `roadmap/simulation/optimal-density.md` | Mapped in the guide | entry for id 100 |
| `roadmap/simulation/subgraph-uniform.md` | Mapped in the guide | entry for id 97 |
| `roadmap/simulation/uniform-conditioning.md` | Mapped in the guide | entry for id 96 |
| `roadmap/simulation/uniform-law.md` | Mapped in the guide | entry for id 95 |
| `sources/README.md` | Mapped in the guide | index of the two source maps below |
| `sources/cdis-probabilites-v.md` | Mapped in the guide | locators of Probabilités V, now the entries of the reading guide's last table |
| `sources/cdis-probabilites.md` | Mapped in the guide | statement ids, chapters and sections of Probabilités I to IV, now the entries and headings of the reading guide |

## Declarations

The `Code` modules declared 165 declarations, private helpers included: 64 ported (with their new
names below; private helpers keep their names), 44 covered by declarations of Mathlib or the root
libraries that predate this change, 12 course statements mapped in the guide (corrections of the
course with their counterexamples, and course forms that follow in one step from the named
declarations), and 45 dropped (proof steps, definitions and a structure that no statement needs,
one-step corollaries of ported declarations, and the generality of Lévy's theorem beyond `ℝᵈ`).
Where a row names a test module, that module checks the step the row describes. Names without a
source are in Mathlib v4.36.0 or in the root libraries.

### `Code/Bridges/ChapterIII.lean`

| Declaration | Disposition | New name, replacement or reason |
| --- | --- | --- |
| `CDIS.map_prod_apply_prod_eq_lintegral_condDistrib` | Covered | `ProbabilityTheory.compProd_map_condDistrib` with `MeasureTheory.Measure.compProd_apply_prod` (Mathlib) |
| `CDIS.condDistrib_ae_eq_of_rectangles` | Covered | `ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd` with `MeasureTheory.Measure.ext_prod` (Mathlib) |
| `CDIS.integral_comp_eq_integral_condDistrib` | Covered | `ProbabilityTheory.compProd_map_condDistrib` with `MeasureTheory.Measure.integral_compProd` (Mathlib) |

### `Code/Bridges/ChapterII.lean`

| Declaration | Disposition | New name, replacement or reason |
| --- | --- | --- |
| `CDIS.correlation` | Dropped | a definition no statement needs; the guide writes the correlation coefficient as `cov[X, Y; P] / (√Var[X; P] * √Var[Y; P])` |
| `CDIS.covariance_correlation_eq_zero_of_indepFun` | Covered | `ProbabilityTheory.IndepFun.covariance_eq_zero` (Mathlib) |
| `CDIS.inner_toLp_two` | Ported | private helper of `MathlibExt/MeasureTheory/Function/L2Space.lean` |
| `CDIS.norm_toLp_two` | Ported | private helper of `MathlibExt/MeasureTheory/Function/L2Space.lean` |
| `CDIS.cauchy_schwarz` | Ported | equality case: `MeasureTheory.abs_integral_mul_eq_sqrt_iff` (`MathlibExt/MeasureTheory/Function/L2Space.lean`), for any measure; the two inequalities are `MeasureTheory.norm_integral_le_integral_norm` and `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg` (Mathlib) |
| `CDIS.indepFun_iff_map_eq_withDensity_mul` | Covered | `ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map` with `MeasureTheory.prod_withDensity` (Mathlib) |

### `Code/Bridges/ChapterI.lean`

| Declaration | Disposition | New name, replacement or reason |
| --- | --- | --- |
| `CDIS.prob_properties` | Covered | `MeasureTheory.measureReal_nonneg`, `MeasureTheory.measureReal_le_one`, `MeasureTheory.probReal_compl_eq_one_sub`, `MeasureTheory.measureReal_mono`, `MeasureTheory.measureReal_union_add_inter`, `MeasureTheory.measureReal_biUnion_finset_le`, `MeasureTheory.measureReal_biUnion_eq_sum_powerset` (Mathlib); the conjunction is the course's id 5 |
| `CDIS.law_eq_of_cdf_eq` | Covered | `MeasureTheory.Measure.eq_of_cdf` (Mathlib) |
| `CDIS.existsUnique_cdf_iff` | Covered | `StieltjesFunction.measure`, `ProbabilityTheory.cdf_measure_stieltjesFunction`, `MeasureTheory.Measure.eq_of_cdf` and the properties of `ProbabilityTheory.cdf` (Mathlib); `MathlibExt.Probability.StieltjesMeasureConstruction.exists_unique_probabilityMeasure_of_stieltjes` |

### `Code/Bridges/ChapterIV.lean`

| Declaration | Disposition | New name, replacement or reason |
| --- | --- | --- |
| `CDIS.markov_abs_pow` | Covered | `MeasureTheory.mul_meas_ge_le_integral_of_nonneg` (Mathlib), applied to `\|X\|ᵖ` |
| `CDIS.not_markov_of_neg` | Guide or test | course correction, stated with its counterexample in the guide |
| `CDIS.chebyshev_abs_sub` | Covered | `ProbabilityTheory.meas_ge_le_variance_div_sq` (Mathlib) |
| `CDIS.not_chebyshev_of_neg` | Guide or test | course correction, stated with its counterexample in the guide |
| `CDIS.lln_ae_and_L1` | Covered | `ProbabilityTheory.strong_law_ae_real`, `ProbabilityTheory.strong_law_Lp` (Mathlib) |
| `CDIS.clt_standardized` | Covered | `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub` with `MeasureTheory.TendstoInDistribution.continuous_comp` for the division by `σ` (Mathlib) |
| `CDIS.exists_tendsto_of_tendsto_charFun` | Dropped | generality not kept: the root `MathlibExt.Probability.LevyContinuityWanted.levy_continuity_of_charFun` states Lévy's continuity theorem on `ℝᵈ` (`EuclideanSpace ℝ (Fin d)`), the course's setting, while the archived lemma held in any finite-dimensional real inner product space. The root theorem is not generalized here: its file is synced from formal-math and its statement has a graph page |

### `Code/ChapterI/DensityCDF.lean`

| Declaration | Disposition | New name, replacement or reason |
| --- | --- | --- |
| `CDIS.continuous_cdf_of_measure_singleton` | Covered | `MathlibExt.Probability.CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero` |
| `CDIS.measure_singleton_and_continuous_cdf` | Covered | absolute continuity with `Real.volume_singleton` (Mathlib), then `MathlibExt.Probability.CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero` |
| `CDIS.cdf_withDensity_eq` | Ported | `ProbabilityTheory.cdf_withDensity_ofReal_eq_integral` (`MathlibExt/Probability/Density/CDF.lean`); the probability-measure instance argument became the hypothesis `∫ f = 1` |
| `CDIS.hasDerivAt_cdf_withDensity` | Ported | `ProbabilityTheory.hasDerivAt_cdf_withDensity_ofReal` (`MathlibExt/Probability/Density/CDF.lean`), with the same change |
| `CDIS.eq_withDensity_deriv_cdf` | Ported | `ProbabilityTheory.eq_withDensity_deriv_cdf` (`MathlibExt/Probability/Density/CDF.lean`) |

### `Code/ChapterII/CovarianceMatrix.lean`

| Declaration | Disposition | New name, replacement or reason |
| --- | --- | --- |
| `CDIS.meanVector` | Dropped | a definition no statement needs: the mean vector is `fun i ↦ ∫ ω, X i ω ∂P`, or the Bochner integral of a vector-valued `X` |
| `CDIS.covMatrix` | Covered | `MathlibExt.Probability.Finance.PortfolioVariance.covMatrix` (arguments in the order `μ`, `X`) |
| `CDIS.dotProduct_covMatrix_mulVec` | Covered | `MathlibExt.Probability.Finance.PortfolioVariance.portfolio_variance_eq_dotProduct_mulVec` |
| `CDIS.covMatrix_posSemidef` | Covered | `ProbabilityTheory.posSemidef_covariance_matrix` |

### `Code/ChapterIII/ConditionalLaws.lean`

| Declaration | Disposition | New name, replacement or reason |
| --- | --- | --- |
| `CDIS.map_apply_eq_lintegral_condDistrib` | Covered | `ProbabilityTheory.condDistrib_comp_map` (Mathlib), evaluated on `B` |
| `CDIS.measure_preimage_eq_tsum_cond` | Ported | generalized to any countable family of pairwise disjoint events covering almost every outcome: `ProbabilityTheory.measure_eq_tsum_cond_mul` (`MathlibExt/Probability/ConditionalProbability.lean`); the fibre form is checked in its test |
| `CDIS.indepFun_iff_condDistrib_ae_eq_const` | Covered | `ProbabilityTheory.condDistrib_ae_eq_const_of_indepFun` and `ProbabilityTheory.indepFun_hasLaw_of_condDistrib_ae_eq_const` |
| `CDIS.indepFun_of_condDistrib_ae_eq_const` | Covered | `ProbabilityTheory.indepFun_hasLaw_of_condDistrib_ae_eq_const` |
| `CDIS.condExpGiven` | Dropped | a definition no statement needs: `∫ y, y ∂condDistrib Y X P x` |
| `CDIS.condExpGivenFun` | Dropped | a definition no statement needs: `∫ y, g (x, y) ∂condDistrib Y X P x` |
| `CDIS.condExp_ae_eq_condExpGiven` | Covered | `ProbabilityTheory.condExp_ae_eq_integral_condDistrib'` (Mathlib), on any probability space |
| `CDIS.condExp_ae_eq_condExpGivenFun` | Covered | `ProbabilityTheory.condExp_prod_ae_eq_integral_condDistrib` (Mathlib) |
| `CDIS.condLExpGivenFun` | Dropped | a definition no statement needs: `∫⁻ y, g (x, y) ∂condDistrib Y X P x` |
| `CDIS.condLExp_ae_eq_condLExpGivenFun` | Ported | `ProbabilityTheory.condLExp_prod_ae_eq_lintegral_condDistrib` (`MathlibExt/Probability/Kernel/CondDistrib.lean`), for `X` and `Y` with values in any measurable space and standard Borel space |
| `CDIS.transferKernel` | Dropped | proof device; the theorem is now stated pointwise, with `(condDistrib Y X μ x).map (g x)` |
| `CDIS.transferKernel_apply` | Dropped | proof step, inlined |
| `CDIS.isMarkovKernel_transferKernel` | Dropped | `ProbabilityTheory.Kernel.IsMarkovKernel.map` (Mathlib) |
| `CDIS.map_compProd_eq_compProd_transferKernel` | Dropped | proof step, inlined |
| `CDIS.condDistrib_comp_prod_ae_eq` | Ported | `ProbabilityTheory.ae_condDistrib_eq_map_condDistrib` (`MathlibExt/Probability/Kernel/CondDistrib.lean`), with a curried `g` |
| `CDIS.condExpGiven_comp_prod_ae_eq` | Guide or test | the course's expectation form of id 59, checked in `MathlibExtTest/Probability/Kernel/CondDistrib.lean` from `ProbabilityTheory.ae_condDistrib_eq_map_condDistrib` |
| `CDIS.condExpGiven_comp_prod_ae_eq_of_indepFun` | Covered | `ProbabilityTheory.ae_condDistrib_eq_map_of_indepFun` with `MeasureTheory.integral_map` |
| `CDIS.condLExpGiven` | Dropped | a definition no statement needs: `∫⁻ z, z ∂condDistrib Z X P x` |
| `CDIS.condLExpGiven_comp_prod_ae_eq` | Dropped | one-step corollary of the ported `ProbabilityTheory.ae_condDistrib_eq_map_condDistrib`, with `MeasureTheory.lintegral_map` |
| `CDIS.condLExpGiven_comp_prod_ae_eq_of_indepFun` | Covered | `ProbabilityTheory.ae_condDistrib_eq_map_of_indepFun` with `MeasureTheory.lintegral_map` |

### `Code/ChapterIII/Densities.lean`

| Declaration | Disposition | New name, replacement or reason |
| --- | --- | --- |
| `CDIS.marginalFst` | Dropped | a definition no statement needs: `fun x ↦ ∫⁻ y, f (x, y) ∂ν` |
| `CDIS.marginalSnd` | Dropped | a definition no statement needs: `fun y ↦ ∫⁻ x, f (x, y) ∂μ` |
| `CDIS.measurable_marginalFst` | Dropped | `Measurable.lintegral_prod_right'` (Mathlib) |
| `CDIS.measurable_marginalSnd` | Dropped | `Measurable.lintegral_prod_left'` (Mathlib) |
| `CDIS.map_fst_withDensity` | Ported | `MeasureTheory.Measure.fst_withDensity_prod` (`MathlibExt/Probability/Density/ConditionalDensity.lean`), for a density with respect to a product of s-finite measures |
| `CDIS.map_snd_withDensity` | Ported | `MeasureTheory.Measure.snd_withDensity_prod` (`MathlibExt/Probability/Density/ConditionalDensity.lean`), likewise |
| `CDIS.hasLaw_fst_of_hasLaw_prod` | Guide or test | the course's form of id 38, checked in `MathlibExtTest/Probability/Density/ConditionalDensity.lean` from `MeasureTheory.Measure.fst_withDensity_prod` |
| `CDIS.hasLaw_snd_of_hasLaw_prod` | Guide or test | likewise, from `MeasureTheory.Measure.snd_withDensity_prod` |
| `CDIS.goodSet` | Dropped | proof device, now a local set |
| `CDIS.measurableSet_goodSet` | Dropped | proof step, inlined |
| `CDIS.condDensity` | Ported | `ProbabilityTheory.condDensity` (`MathlibExt/Probability/Density/ConditionalDensity.lean`), which takes the reference measure `ν` of the second coordinate |
| `CDIS.lintegral_condDensity` | Ported | `ProbabilityTheory.lintegral_condDensity`, with the hypotheses `0 < f_X(x)` and `f_X(x) < ∞` stated directly |
| `CDIS.condDensity_mul_marginalFst` | Ported | `ProbabilityTheory.condDensity_mul_lintegral` |
| `CDIS.kernelDensity` | Dropped | proof device, replaced by a piecewise kernel inside the proof |
| `CDIS.measurable_kernelDensity` | Dropped | proof step |
| `CDIS.condDensityKernel` | Dropped | proof device, now local to the proof |
| `CDIS.condDensityKernel_apply` | Dropped | proof step |
| `CDIS.condDensityKernel_apply_of_mem` | Dropped | proof step |
| `CDIS.measurable_condDensity` | Ported | `ProbabilityTheory.measurable_condDensity`, now joint measurability |
| `CDIS.isMarkovKernel_condDensityKernel` | Dropped | proof step |
| `CDIS.ae_marginalFst_ne_top` | Dropped | proof step, inlined |
| `CDIS.withDensity_eq_compProd_condDensityKernel` | Dropped | proof step, inlined |
| `CDIS.lintegral_eq_one_of_hasLaw` | Dropped | proof step, inlined |
| `CDIS.condDistrib_ae_eq_condDensityKernel` | Dropped | kernel form of the next statement, about the proof device |
| `CDIS.ae_mem_goodSet` | Dropped | proof step, inlined |
| `CDIS.condDistrib_ae_eq_withDensity_condDensity` | Ported | `ProbabilityTheory.condDistrib_ae_eq_withDensity_condDensity` (`MathlibExt/Probability/Density/ConditionalDensity.lean`), for densities with respect to a product of s-finite measures |
| `CDIS.lintegral_comp_eq_lintegral_condDensity` | Ported | `ProbabilityTheory.lintegral_comp_eq_lintegral_condDensity` (`MathlibExt/Probability/Density/ConditionalDensity.lean`) |
| `CDIS.integral_comp_eq_integral_condDensity` | Ported | `ProbabilityTheory.integral_comp_eq_integral_condDensity` (same module) |
| `CDIS.measure_mem_prod_eq` | Guide or test | id 52 for the indicator of `B₁ × B₂`; follows from `ProbabilityTheory.lintegral_comp_eq_lintegral_condDensity`, checked in `MathlibExtTest/Probability/Density/ConditionalDensity.lean` |
| `CDIS.ae_marginalSnd_eq_lintegral_condDensity` | Ported | `ProbabilityTheory.ae_lintegral_eq_lintegral_condDensity_mul` (`MathlibExt/Probability/Density/ConditionalDensity.lean`) |
| `CDIS.condDensitySnd` | Dropped | a definition no statement needs: `f (x, y) / ∫⁻ x', f (x', y) ∂μ` |
| `CDIS.condDensitySnd_eq` | Guide or test | Bayes' formula for densities (id 54), `ProbabilityTheory.condDensity_mul_lintegral` divided by the second marginal, checked in `MathlibExtTest/Probability/Density/ConditionalDensity.lean` |
| `CDIS.indepFun_iff_ae_withDensity_condDensity_eq` | Ported | `ProbabilityTheory.indepFun_iff_ae_withDensity_condDensity_eq` (`MathlibExt/Probability/Density/ConditionalDensity.lean`) |
| `CDIS.indepFun_iff_exists_condDensity_ae_eq` | Ported | `ProbabilityTheory.indepFun_iff_exists_condDensity_ae_eq` (same module) |

### `Code/ChapterIV/Continuity.lean`

| Declaration | Disposition | New name, replacement or reason |
| --- | --- | --- |
| `CDIS.tendsto_ae_comp_continuous` | Covered | `Filter.Tendsto.comp` with `Continuous.tendsto`, under `Filter.Eventually.mono` (Mathlib) |
| `CDIS.tendstoInMeasure_comp_continuous` | Ported | `MeasureTheory.TendstoInMeasure.continuous_comp` (`MathlibExt/Probability/ConvergenceInProbability.lean`), for pseudo-extended-metric spaces |

### `Code/ChapterIV/Gaussian.lean`

| Declaration | Disposition | New name, replacement or reason |
| --- | --- | --- |
| `CDIS.memLp_two_coord_comp` | Dropped | `ContinuousLinearMap.comp_memLp'` with `EuclideanSpace.proj` (Mathlib) |
| `CDIS.memLp_two_coord` | Dropped | likewise |
| `CDIS.inner_eq_sum_mul` | Dropped | `PiLp.inner_apply` (Mathlib) |
| `CDIS.covarianceBilin_self_eq_covMatrix` | Covered | `ProbabilityTheory.covarianceBilin_self` (Mathlib) with `MathlibExt.Probability.Finance.PortfolioVariance.portfolio_variance_eq_dotProduct_mulVec` |
| `CDIS.meanVector_coord` | Dropped | `ContinuousLinearMap.integral_comp_comm` (Mathlib) |
| `CDIS.charFun_eq_of_isGaussian` | Covered | `ProbabilityTheory.IsGaussian.charFun_eq'` (Mathlib), with the covariance as a bilinear form |
| `CDIS.eq_multivariateGaussian_of_charFun_eq` | Covered | `MeasureTheory.Measure.ext_of_charFun` with `ProbabilityTheory.charFun_multivariateGaussian` (Mathlib) |
| `CDIS.isGaussian_iff_exists_charFun_eq` | Covered | `ProbabilityTheory.isGaussian_iff_gaussian_charFun` (Mathlib), with the covariance as a bilinear form instead of a matrix |
| `CDIS.mean_covMatrix_of_charFun_eq` | Covered | `ProbabilityTheory.gaussian_charFun_congr`, or `ProbabilityTheory.integral_id_multivariateGaussian` with `ProbabilityTheory.covariance_eval_multivariateGaussian` (Mathlib) |

### `Code/ChapterIV/Independence.lean`

| Declaration | Disposition | New name, replacement or reason |
| --- | --- | --- |
| `CDIS.iIndep_biSup_of_pairwise_disjoint` | Ported | `ProbabilityTheory.iIndep_biSup_of_pairwise_disjoint` (`MathlibExt/Probability/Independence/Blocks.lean`), with the proof that was a private lemma of `MathlibExt/Probability/RandomWalkFDD.lean` (adapted from `v1/Atlas/FourierAnalysis/code/BrownianMotion.lean`), which now uses it |
| `CDIS.iIndepFun_consequences` | Guide or test | id 66, checked in `MathlibExtTest/Probability/Independence/Blocks.lean` from `ProbabilityTheory.iIndepFun.precomp`, `ProbabilityTheory.iIndepFun.comp` (Mathlib) and `ProbabilityTheory.iIndep_biSup_of_pairwise_disjoint` |

### `Code/ChapterIV/MultiCLT.lean`

| Declaration | Disposition | New name, replacement or reason |
| --- | --- | --- |
| `CDIS.hasLaw_inner_multivariateGaussian` | Covered | `ProbabilityTheory.IsGaussian.map_eq_gaussianReal` with `ProbabilityTheory.covarianceBilin_multivariateGaussian` (Mathlib) |
| `CDIS.tendstoInDistribution_multivariate_clt` | Covered | `ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub` and `ProbabilityTheory.exists_tendstoInDistribution_sqrt_smul_mean_sub`, in any finite-dimensional real inner product space |

### `Code/ChapterV/BoxMuller.lean`

| Declaration | Disposition | New name, replacement or reason |
| --- | --- | --- |
| `CDIS.boxMuller` | Ported | `ProbabilityTheory.boxMuller` (`MathlibExt/Probability/Distributions/BoxMuller.lean`) |
| `CDIS.measurable_boxMuller` | Ported | `ProbabilityTheory.measurable_boxMuller` (`MathlibExt/Probability/Distributions/BoxMuller.lean`) |
| `CDIS.image_exp_neg_sq_Ioi` | Ported | private helper of `MathlibExt/Probability/Distributions/BoxMuller.lean` |
| `CDIS.image_affine_Ioo` | Ported | private helper of `MathlibExt/Probability/Distributions/BoxMuller.lean` |
| `CDIS.lintegral_Ioo_eq_lintegral_Ioi` | Ported | private helper of `MathlibExt/Probability/Distributions/BoxMuller.lean` |
| `CDIS.lintegral_Ioo_eq_lintegral_Ioo_pi` | Ported | private helper of `MathlibExt/Probability/Distributions/BoxMuller.lean` |
| `CDIS.boxMuller_subst` | Ported | private helper of `MathlibExt/Probability/Distributions/BoxMuller.lean` |
| `CDIS.gaussianPDF2` | Ported | private helper of `MathlibExt/Probability/Distributions/BoxMuller.lean` |
| `CDIS.measurable_gaussianPDF2` | Ported | private helper of `MathlibExt/Probability/Distributions/BoxMuller.lean` |
| `CDIS.gaussianReal_prod_eq_withDensity` | Ported | private helper of `MathlibExt/Probability/Distributions/BoxMuller.lean` |
| `CDIS.gaussianPDF2_polarCoord_symm` | Ported | private helper of `MathlibExt/Probability/Distributions/BoxMuller.lean` |
| `CDIS.map_neg_gaussianReal_prod` | Ported | private helper of `MathlibExt/Probability/Distributions/BoxMuller.lean` |
| `CDIS.lintegral_boxMuller` | Ported | private helper of `MathlibExt/Probability/Distributions/BoxMuller.lean` |
| `CDIS.map_boxMuller` | Ported | `ProbabilityTheory.map_boxMuller` (`MathlibExt/Probability/Distributions/BoxMuller.lean`) |
| `CDIS.hasLaw_boxMuller` | Ported | `ProbabilityTheory.hasLaw_boxMuller` (`MathlibExt/Probability/Distributions/BoxMuller.lean`) |
| `CDIS.boxMuller_gaussian` | Guide or test | the course's form of id 98, checked in `MathlibExtTest/Probability/Distributions/BoxMuller.lean` from `ProbabilityTheory.hasLaw_boxMuller` |

### `Code/ChapterV/ImportanceSampling.lean`

| Declaration | Disposition | New name, replacement or reason |
| --- | --- | --- |
| `CDIS.integral_withDensity_ofReal` | Ported | private helper of `MathlibExt/Probability/ImportanceSampling.lean` |
| `CDIS.integrable_withDensity_ofReal_iff` | Ported | private helper of `MathlibExt/Probability/ImportanceSampling.lean` |
| `CDIS.isProbabilityMeasure_withDensity_ofReal` | Ported | `ProbabilityTheory.isProbabilityMeasure_withDensity_ofReal` (`MathlibExt/Probability/Density/CDF.lean`), for any measure |
| `CDIS.integral_mul_eq_integral_ratio` | Dropped | an almost-everywhere identity under the integral (`h f = (h f / g) g` where `g ≠ 0`), used inside the proofs; the guide states it with its corrected hypothesis |
| `CDIS.not_forall_integral_withDensity_ratio_eq` | Guide or test | course correction for id 99, checked in `MathlibExtTest/Probability/ImportanceSampling.lean` |
| `CDIS.sq_integral_le_integral_sq_div` | Ported | `MathlibExt.Probability.ImportanceSampling.sq_integral_le_integral_sq_div` (`MathlibExt/Probability/ImportanceSampling.lean`) |
| `CDIS.sq_div_optimal_eq` | Ported | private helper of `MathlibExt/Probability/ImportanceSampling.lean` |
| `CDIS.integral_sq_div_optimal` | Ported | private helper of `MathlibExt/Probability/ImportanceSampling.lean` |
| `CDIS.isMinOn_optimal_density` | Ported | private helper of `MathlibExt/Probability/ImportanceSampling.lean` |
| `CDIS.mul_ratio_eq` | Ported | private helper of `MathlibExt/Probability/ImportanceSampling.lean` |
| `CDIS.tendsto_importanceSampling` | Ported | `MathlibExt.Probability.ImportanceSampling.tendsto_importanceSampling` (`MathlibExt/Probability/ImportanceSampling.lean`) |
| `CDIS.tendsto_importanceSampling_normalized` | Ported | `MathlibExt.Probability.ImportanceSampling.tendsto_importanceSampling_normalized` (`MathlibExt/Probability/ImportanceSampling.lean`) |
| `CDIS.variance_importanceSampling` | Ported | `MathlibExt.Probability.ImportanceSampling.variance_importanceSampling` (`MathlibExt/Probability/ImportanceSampling.lean`) |
| `CDIS.memLp_two_ratio_iff` | Ported | `MathlibExt.Probability.ImportanceSampling.memLp_two_ratio_iff` (`MathlibExt/Probability/ImportanceSampling.lean`) |
| `CDIS.variance_importanceSampling_estimator` | Ported | `MathlibExt.Probability.ImportanceSampling.variance_importanceSampling_estimator` (`MathlibExt/Probability/ImportanceSampling.lean`) |
| `CDIS.admissibleDensities` | Ported | `MathlibExt.Probability.ImportanceSampling.admissibleDensities` (`MathlibExt/Probability/ImportanceSampling.lean`) |
| `CDIS.optimalDensity` | Ported | `MathlibExt.Probability.ImportanceSampling.optimalDensity` (`MathlibExt/Probability/ImportanceSampling.lean`) |
| `CDIS.variance_eq_of_mem_admissibleDensities` | Ported | private helper of `MathlibExt/Probability/ImportanceSampling.lean` |
| `CDIS.isMinOn_variance_optimalDensity` | Ported | `MathlibExt.Probability.ImportanceSampling.isMinOn_variance_optimalDensity` (`MathlibExt/Probability/ImportanceSampling.lean`) |
| `CDIS.variance_estimator_optimal_le` | Ported | `MathlibExt.Probability.ImportanceSampling.variance_estimator_optimal_le` (`MathlibExt/Probability/ImportanceSampling.lean`) |

### `Code/ChapterV/Inversion.lean`

| Declaration | Disposition | New name, replacement or reason |
| --- | --- | --- |
| `CDIS.genInv` | Covered | `ProbabilityTheory.cdfQuantile`, equal on `(0, 1)` and `0` elsewhere (the archived function returned a genuine infimum at `1`) |
| `CDIS.nonempty_setOf_le` | Dropped | proof step; `MathlibExt/Probability/Quantile.lean` has the same private lemma |
| `CDIS.bddBelow_setOf_le` | Dropped | proof step; likewise |
| `CDIS.le_apply_genInv` | Covered | `ProbabilityTheory.cdfQuantile_mem` |
| `CDIS.genInv_le_iff` | Covered | `ProbabilityTheory.cdfQuantile_le_iff` |
| `CDIS.lt_genInv_of_apply_lt` | Covered | `ProbabilityTheory.cdfQuantile_le_iff`, negated |
| `CDIS.le_genInv_of_apply_lt` | Covered | `ProbabilityTheory.cdfQuantile_le_iff`, negated |
| `CDIS.monotoneOn_genInv` | Covered | `ProbabilityTheory.cdfQuantile_monoOn` |
| `CDIS.genInv_apply_le` | Covered | `ProbabilityTheory.cdfQuantile_le_iff` with `u = F(x) ∈ (0, 1)` |
| `CDIS.apply_genInv_of_mem_range` | Ported | `ProbabilityTheory.cdf_cdfQuantile_eq_of_mem_range` (`MathlibExt/Probability/Quantile.lean`) |
| `CDIS.genInv_of_nonpos` | Dropped | value of the archived function off `(0, 1)`; `ProbabilityTheory.cdfQuantile` is `0` there by definition |
| `CDIS.genInv_of_one_lt` | Dropped | likewise |
| `CDIS.genInv_cdf_dirac_one` | Dropped | value of the archived function at `1`, which `ProbabilityTheory.cdfQuantile` sets to `0` |
| `CDIS.measurable_genInv` | Covered | `ProbabilityTheory.measurable_cdfQuantile` |
| `CDIS.measurable_genInv_cdf` | Covered | `ProbabilityTheory.measurable_cdfQuantile` |
| `CDIS.volume_Ioo_inter_Iic` | Dropped | proof step |
| `CDIS.map_genInv_cdf` | Covered | `ProbabilityTheory.map_cdfQuantile_restrict_Icc` (uniform law on `[0, 1]`, which equals that on `(0, 1)`) |
| `CDIS.hasLaw_genInv_cdf` | Covered | `ProbabilityTheory.map_cdfQuantile_restrict_Icc` with `ProbabilityTheory.HasLaw.comp` (Mathlib) |
| `CDIS.hasLaw_genInv_cdf_map` | Covered | the case `μ = P.map X` of the previous row |
| `CDIS.IsCdfBijection` | Dropped | a structure no statement needs: its fields (`isOpen`, `mapsTo`, `mapsTo_inv`, `left_inv`, `right_inv`) are the explicit hypotheses of `ProbabilityTheory.eqOn_cdfQuantile_of_cdf_inverse` and `ProbabilityTheory.map_volume_restrict_Icc_eq_of_cdf_inverse`, except `mapsTo`, which they do not need |
| `CDIS.exists_Ioo_subset_of_isOpen` | Dropped | proof step; `Metric.isOpen_iff` (Mathlib) |
| `CDIS.IsCdfBijection.genInv_eq` | Ported | `ProbabilityTheory.eqOn_cdfQuantile_of_cdf_inverse` (`MathlibExt/Probability/Quantile.lean`) |
| `CDIS.IsCdfBijection.hasLaw_comp` | Ported | `ProbabilityTheory.map_volume_restrict_Icc_eq_of_cdf_inverse` (`MathlibExt/Probability/Quantile.lean`), in the form of measures; the form for random variables follows with `ProbabilityTheory.HasLaw.comp` |
| `CDIS.IsCdfBijection.map_cdf` | Ported | generalized to every continuous distribution function: `ProbabilityTheory.map_cdf_eq_volume_restrict_Icc` (`MathlibExt/Probability/Quantile.lean`), with `ProbabilityTheory.continuous_cdf_of_Ioo_subset_range` for the course's case |
| `CDIS.IsCdfBijection.hasLaw_cdf_comp` | Guide or test | second claim of id 92 for random variables; follows from the ported `ProbabilityTheory.map_cdf_eq_volume_restrict_Icc` and `ProbabilityTheory.continuous_cdf_of_Ioo_subset_range` with `ProbabilityTheory.HasLaw.comp`; the form of measures is checked in `MathlibExtTest/Probability/Quantile.lean` |
| `CDIS.isCdfBijection_expMeasure` | Guide or test | the exponential example of id 92, checked in `MathlibExtTest/Probability/Quantile.lean` with `ProbabilityTheory.map_volume_restrict_Icc_eq_of_cdf_inverse` |

### `Code/ChapterV/Rejection.lean`

| Declaration | Disposition | New name, replacement or reason |
| --- | --- | --- |
| `CDIS.map_cond_preimage` | Ported | private helper of `MathlibExt/Probability/Distributions/UniformRegion.lean` |
| `CDIS.isUniform_cond_preimage` | Ported | `MeasureTheory.pdf.IsUniform.cond_preimage` (`MathlibExt/Probability/Distributions/UniformRegion.lean`); the measurability hypothesis on `U`, implied by uniformity, is gone |
| `CDIS.subgraph` | Dropped | replaced by Mathlib's `regionBetween 0 f univ`, the open region `{0 < y < f(x)}` |
| `CDIS.measurableSet_subgraph` | Dropped | replaced by `measurableSet_regionBetween` (Mathlib) |
| `CDIS.ofReal_mul_volume_preimage_mul` | Ported | private helper of `MathlibExt/Probability/Distributions/UniformRegion.lean`, for the open interval and any real `c` |
| `CDIS.isUniform_subgraph` | Ported | `MeasureTheory.pdf.isUniform_regionBetween` (`MathlibExt/Probability/Distributions/UniformRegion.lean`), on the open region and without assuming `f ≥ 0` |

## Course statements

The roadmap had one article for each of the course's 99 statements with mathematical content;
ids 0, 1 and 91 had none. The reading guide has one entry for each of the 99, naming the
declaration that proves it, or the declarations it follows from and how, or saying that it is
not formalized (one statement) or formalized in part (two), and lists the course's corrections
(three false statements, a misprinted sign and three implicit hypotheses).

