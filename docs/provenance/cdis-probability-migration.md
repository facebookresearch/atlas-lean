# Migration of `Atlas/CDISProbability`

Part of [#5408](https://github.com/facebookresearch/atlas-lean/issues/5408); see also the
[remaining-Atlas record](remaining-atlas.md).

The CDIS probability development formalizes the probability chapters (Probabilités I to V) of CDIS,
*Calcul Différentiel, Intégral et Stochastique*, the Mines Paris course by Sébastien Boisgérault,
Thomas Romary, Emilie Chautru and Pauline Bernard
([source](https://github.com/boisgera/CDIS), commit `afa15a2`, CC BY-NC-SA 4.0). Its 17 `Code`
modules were ported from Lean and Mathlib `v4.34.0` to the root toolchain (Lean and Mathlib
`v4.36.0`) and moved into `MathlibExt` by subject. The namespace `CDIS` and the declaration names
are kept, except for the two declarations that existing ones replace (below). The course
statements and their ids, cited in the docstrings, come from the course; the Lean is original
work, and `NOTICE` records the attribution.

## Archive

The development is no longer in the repository tree. Its last version is archived at revision
[`58bec24aac8a2424ce558edca81652a2ccb07fd0`](https://github.com/facebookresearch/atlas-lean/tree/58bec24aac8a2424ce558edca81652a2ccb07fd0/Atlas/CDISProbability),
the commit that added it and its last change. Every source path in this record is a path under
`Atlas/CDISProbability/` at that revision. Besides its `Code` modules, the directory held:

- `Code.lean`, the root import file: not ported, since Lake builds every module of `MathlibExt`;
- `Verify.lean`, `Verify/Axioms.lean` and `Verify/RoadmapNames.lean`: not ported. The axiom
  audit checked that every `Code` declaration depends only on `propext`, `Classical.choice` and
  `Quot.sound` and lies in namespace `CDIS`; the root build's compiled-environment audit now checks
  the axioms of every module. The roadmap-name check, with its two helpers `roadmapFrontmatter`
  and `roadmapNames`, checked the archived roadmap;
- `README.md`, with the main results and the corrections to the course (below);
- `NOTICE.md`, the development's notice, whose attribution `NOTICE` now carries;
- `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` of the standalone Lake package;
- `roadmap/` (111 files), one article per course statement with content (99 of the 102 tagged
  statements): 52 cite only the Mathlib declarations that state them, 37 name `CDIS` declarations
  (6 of them also cite Mathlib), and 10 (ids 10, 11, 13, 26, 45, 70, 73, 77, 78 and 83) are
  described but not formalized;
- `sources/` (3 files), which map the articles to the course sections.

These stay in the archive. The root graph gets pages for the new modules from their docstrings in
the graph-sync batch, not from the archived roadmap; the ten statements without Lean get no page
from this migration.

## Modules

| Source file | Module | Course statements |
| --- | --- | --- |
| `Code/Bridges/ChapterI.lean` | `MathlibExt.Probability.Distributions.CDFCharacterization` | ids 5, 24, 25 |
| `Code/Bridges/ChapterII.lean` | `MathlibExt.Probability.Moments.CorrelationCauchySchwarz` | ids 33, 34, 42, 44 |
| `Code/Bridges/ChapterIII.lean` | `MathlibExt.Probability.Kernel.CondDistribRectangles` | id 53 |
| `Code/Bridges/ChapterIV.lean` | `MathlibExt.Probability.ClassicalLimitTheorems` | ids 62, 63, 74, 79, 90 |
| `Code/ChapterI/DensityCDF.lean` | `MathlibExt.Probability.Density.DistributionFunction` | id 28 |
| `Code/ChapterII/CovarianceMatrix.lean` | `MathlibExt.Probability.Moments.CovarianceMatrix` | ids 39, 40 |
| `Code/ChapterIII/ConditionalLaws.lean` | `MathlibExt.Probability.Kernel.ConditionalLaws` | ids 54-57, 59 |
| `Code/ChapterIII/Densities.lean` | `MathlibExt.Probability.Density.ConditionalDensity` | ids 38, 51, 52, 54, 55 |
| `Code/ChapterIV/Continuity.lean` | `MathlibExt.Probability.ConvergenceInProbabilityContinuous` | id 72 |
| `Code/ChapterIV/Gaussian.lean` | `MathlibExt.Probability.Distributions.GaussianCharFunCharacterization` | id 89 |
| `Code/ChapterIV/Independence.lean` | `MathlibExt.Probability.Independence.SequenceConsequences` | id 66 |
| `Code/ChapterIV/MultiCLT.lean` | `MathlibExt.Probability.Statistics.MultivariateCLTCovarianceMatrix` | id 80 |
| `Code/ChapterV/BoxMuller.lean` | `MathlibExt.Probability.Distributions.BoxMuller` | id 98 |
| `Code/ChapterV/ImportanceSampling.lean` | `MathlibExt.Probability.ImportanceSampling` | ids 99, 100 |
| `Code/ChapterV/Inversion.lean` | `MathlibExt.Probability.InversionMethod` | ids 92-94, 101 |
| `Code/ChapterV/Rejection.lean` | `MathlibExt.Probability.RejectionSampling` | ids 96, 97 |

`Code/Bridges/` proved course statements from existing Mathlib results; each bridge module moved
to the subject of its statements like the others.

## Declarations replaced by existing ones

| Removed declaration | Replacement |
| --- | --- |
| `CDIS.law_eq_of_cdf_eq` (id 24) | `MeasureTheory.Measure.eq_of_cdf (P.map X) (P.map Y) h`, of which it was this instance |
| `CDIS.indepFun_of_condDistrib_ae_eq_const` (id 55) | `ProbabilityTheory.indepFun_hasLaw_of_condDistrib_ae_eq_const` (`MathlibExt/Probability/Statistics/LinearModel/RandomDesign.lean`), which assumes `AEMeasurable` rather than `Measurable` variables and gives the law as `HasLaw Y ν P` |

`CDIS.indepFun_iff_exists_condDensity_ae_eq`, which used the second, now uses its replacement.
The other 163 named declarations keep their names (141 theorems).

## Related results kept

These root results are close to a `CDIS` declaration, and both stay:

- `MathlibExt.Probability.LevyContinuityWanted.levy_continuity_of_charFun` is Lévy's continuity
  theorem on `EuclideanSpace ℝ (Fin d)`; `CDIS.exists_tendsto_of_tendsto_charFun` proves it on every
  finite-dimensional real inner product space.
- `ProbabilityTheory.cdfQuantile` agrees with `CDIS.genInv` on `]0,1[`, and
  `ProbabilityTheory.map_cdfQuantile_restrict_Icc` is the inversion method for it; `CDIS.genInv`
  is the course's generalized inverse, whose value at `1` differs.
- `MathlibExt.Probability.Finance.PortfolioVariance.covMatrix` is the same matrix as
  `CDIS.covMatrix`, with its arguments in the other order, and
  `portfolio_variance_eq_dotProduct_mulVec` is the identity `CDIS.dotProduct_covMatrix_mulVec`
  for it. The `CDIS` pair stays because the statements of ids 80 and 89 are written with
  `CDIS.covMatrix`; replacing it would change those statements, which a migration does not do.
- `ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub` is the multivariate central limit
  theorem with a limit described by its projections; `CDIS.tendstoInDistribution_multivariate_clt`
  states it with the limit law `multivariateGaussian 0 C` for the covariance matrix `C`.
- `MathlibExt.Probability.CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero` is
  pointwise; `CDIS.continuous_cdf_of_measure_singleton` is its global consequence.
- `MathlibExt/Probability/RandomWalkFDD.lean` proves `iIndep_biSup_of_disjoint` as a declaration
  private to its module; `CDIS.iIndep_biSup_of_pairwise_disjoint` is the public one.

## Corrections to the course

From the archived `README.md`. Three statements are false as written, and the Lean proves the
counterexamples and the corrected versions: Markov's inequality, stated for `a ∈ ℝ*`, fails for
`a < 0` (`CDIS.not_markov_of_neg`; corrected with `a > 0` in `CDIS.markov_abs_pow`); the
Bienaymé-Chebyshev inequality does not quantify `a` and fails for `a < 0`
(`CDIS.not_chebyshev_of_neg`; `CDIS.chebyshev_abs_sub`); and the importance sampling identity
needs `g > 0` almost everywhere where `h f ≠ 0` (`CDIS.not_forall_integral_withDensity_ratio_eq`;
`CDIS.integral_mul_eq_integral_ratio`). The course also misprints the sign of the last term of
Poincaré's formula (id 5), which `CDIS.prob_properties` states with `(-1)^(n+1)`. Three statements
need a hypothesis the course leaves implicit: the conditional density (id 51) needs
`f_X(x) < ∞` as well as `f_X(x) > 0`, `F⁻(F(x)) ≤ x` (id 101) needs `F(x) > 0`, and the optimal
instrumental density (id 100) needs `0 < ∫ |h| f < ∞`.

## Port changes

- **Module system.** Each file is a `module` with `public import`s and an
  `@[expose] public section`. Four modules import a Mathlib file directly that Mathlib
  `v4.34.0` brought in through other imports: `Mathlib.MeasureTheory.Measure.Prokhorov` and
  `Mathlib.MeasureTheory.Measure.LevyProkhorovMetric` (`ClassicalLimitTheorems`),
  `Mathlib.MeasureTheory.Measure.Lebesgue.Basic` (`RejectionSampling`) and
  `Mathlib.Probability.Distributions.Gaussian.Fernique` (`GaussianCharFunCharacterization`,
  `MultivariateCLTCovarianceMatrix`).
- **Mathlib changes.** `RejectionSampling` writes the almost-everywhere equality of sets with
  `ae_eq_set_inter` and `Filter.EventuallyEqSet.rfl`.
- **Documentation.** Module notes name the root modules instead of `Code` paths, and the
  inversion-method note the Mathlib version it was checked against.
