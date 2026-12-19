# Derived inverse systems and completion

For an inverse-system category of modules, the right derived functors of inverse limit
measure its failure to preserve exact sequences. Roos-type models, homotopy inverse limits
and cohomology comparison sequences describe this derived object under their indexing and
product hypotheses.

For a diagram of modules on an arbitrary small category, the product over strings of
composable index arrows gives the Roos cochain model; its degree-zero kernel is the ordinary
limit and its higher cohomology gives the derived limits. This construction is functorial in
the coefficients. For diagrams of complexes, derived and homotopy inverse limits require
compatible model and totalization choices; their cohomology comparisons retain the relevant
boundedness or convergence hypotheses. Arbitrary diagrams are kept separate from the
countable product–difference triangle.

The countable product–difference, Milnor and Mittag-Leffler cases are existing mathematical
landmarks linked below. Arbitrary small indexing categories, coefficient/indexing
comparisons and adic completion form the wider scope. Completion adds continuity and
vanishing questions; existence of an ordinary limit alone does not imply its exactness.

## Existing mathematical landmarks

- [The derived-limit and product–difference results](../../../AlgebraicGeometry/grothendieck-topologies/first-pro-etale-cohomology/derived-limits-of-abelian-groups.md)
- [The Milnor short exact sequences](../../../AlgebraicGeometry/grothendieck-topologies/first-pro-etale-cohomology/milnor-sequences-for-derived-limits.md)
- [The tower cokernel construction](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/first-derived-limit-of-a-tower.md)
- [The Mittag-Leffler vanishing result](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/mittag-leffler-towers-have-vanishing-lim-one.md)

The wider scope retains arbitrary small indexing categories, Roos models, coefficient and
indexing comparisons, homotopy inverse limits, and adic completion. The countable landmarks
are reference points for those constructions, not new copies of their statement pages.

In the commutative-ring branch, a finitely generated ideal admits the derived-completion
construction through Koszul systems and the localization-orthogonality criterion in the
derived category.
Comparison with the inverse limit of the derived quotients requires its own hypotheses:
for a Noetherian ring it agrees with that construction, while this identification can fail
for a general ring. General-ring and ideal-dependent completion methods, coefficient
comparisons and continuity conditions remain part of the programme; ordinary completion
and derived completion are distinguished.

## Expansion

Separate arbitrary small diagrams from countable towers and Mittag–Leffler specializations.
Construct natural comparisons under coefficient and indexing functors. Relate completion
maps to actual compatible sections and state when homology commutes with a limit; ordinary
limit existence does not establish exactness.

### Finite-window image and kernel towers

For a filtered complex and fixed degree, retain its original finite-window homology maps
to the first filtration grade. Form their actual image objects and the kernels of the
maps onto those images. Apply the native limit and right-derived-limit sequence to this
short exact sequence of inverse systems under its stated existence and product hypotheses.
The connecting map records the obstruction to choosing compatible representatives.

Compare the literal total-cohomology reader with those same finite-window projections.
A useful lifting criterion proves that its connecting obstruction vanishes on the
relevant classes. The kernel tower used by this criterion must be identified; a degree-tail
tower or the pre-coefficient augmentation cokernels cannot silently replace it. Exact
countable products and a Milnor comparison retain their respective assumptions.

## Depends on

- [The derived category](../homotopy-and-derived-categories/derived-category.md)
- [Unbounded inverse-limit model methods](../homotopy-and-derived-categories/unbounded-resolution-methods.md)

## Proof depends on

- [Derived limits of abelian groups](../../../AlgebraicGeometry/grothendieck-topologies/first-pro-etale-cohomology/derived-limits-of-abelian-groups.md)
- [Milnor sequences](../../../AlgebraicGeometry/grothendieck-topologies/first-pro-etale-cohomology/milnor-sequences-for-derived-limits.md)
- [The first derived limit of a tower](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/first-derived-limit-of-a-tower.md)
- [Mittag-Leffler vanishing](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/mittag-leffler-towers-have-vanishing-lim-one.md)
- [The ordinary limit universal property](../../limits-and-colimits/limits-of-diagrams/limit-of-diagram.md)

## Publication supplement

15 December 2026. Public source for [native infinity restart](https://github.com/facebookresearch/atlas-lean/pull/54713)
and [countable-diagram exact target transport](https://github.com/facebookresearch/atlas-lean/pull/54731)
provides comparison support. Native validation is pending. The actual finite-window
kernel tower and its compatible-representative connecting obstruction remain distinct
from finite-start invariance and its preserved infinity quotient.

## Sources

- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, [book](https://doi.org/10.1017/CBO9781139644136), “Spectral Sequences” and “The Derived Category”.
- Sergei I. Gelfand and Yuri I. Manin, *Methods of Homological Algebra*, second edition, Springer, 2003, [Derived Categories and Derived Functors](https://doi.org/10.1007/978-3-662-12492-5_3), [Introduction to Homotopic Algebra](https://doi.org/10.1007/978-3-662-12492-5_5).
- The Stacks Project, “Derived limits” ([Tag 08TB](https://stacks.math.columbia.edu/tag/08TB)) and “Rlim of abelian groups” ([Tag 07KV](https://stacks.math.columbia.edu/tag/07KV)), at revision `a04446e57ec1fbc252a871afcec7752fb2807b14`, for the countable product–difference model and its cohomology comparisons.
- The Stacks Project, “Cohomology on a category” ([Tag 08RY](https://stacks.math.columbia.edu/tag/08RY)), especially the product-over-arrows construction ([Tag 08RZ](https://stacks.math.columbia.edu/tag/08RZ)), at revision `a04446e57ec1fbc252a871afcec7752fb2807b14`, for arbitrary small indexing categories; the same module computation is covered by “Cohomology of modules” ([Tag 03FA](https://stacks.math.columbia.edu/tag/03FA)) and its agreement with underlying abelian cohomology ([Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)) at that revision.
- The Stacks Project, “Derived Completion” ([Tag 091N](https://stacks.math.columbia.edu/tag/091N)) and “Derived completion for Noetherian rings” ([Tag 0BKH](https://stacks.math.columbia.edu/tag/0BKH)), at revision `a04446e57ec1fbc252a871afcec7752fb2807b14`, for general-ring constructions and the hypotheses of the derived-quotient comparison.
- Jan-Erik Roos, [*Derived functors of inverse limits revisited*](https://doi.org/10.1112/S0024610705022416), Journal of the London Mathematical Society, 2006.
- Aldridge K. Bousfield and Daniel M. Kan, *Homotopy Limits, Completions and Localizations*, Springer, 1972, [“Homotopy inverse limits”](https://doi.org/10.1007/978-3-540-38117-4_11).


## Further public source, 15 December 2026

[Single-complex cycles, adjunctions and local limit APIs](https://github.com/facebookresearch/atlas-lean/pull/54807)
and the [seventeen-module homological algebra source batch](https://github.com/facebookresearch/atlas-lean/pull/54760)
provide further comparison interfaces. Native validation is pending. The original
inverse-system target and compatible lifting conditions in this milestone remain
explicit requirements.
