# Resolution comparisons for sheaves and diagrams

For a single covering, the [Čech spectral sequence](cech-spectral-sequence.md)
relates the cohomology of its multiple intersections to that of the covered object.
The [acyclic covering criterion](cech-comparison-for-acyclic-coverings.md) specifies
when the Čech complex of the sheaf itself suffices. The
[hypercover comparison](hypercover-descent-for-injective-resolutions.md) instead
uses a resolution of the coefficients in every simplicial degree.

## Expansion

- **Diagram categories.** Separate resolutions in a functor category from resolutions
  of individual values. Compare derived sections and limits with their concrete
  models, specifying the products required by the indexing category and which
  limits a change of coefficients must preserve, separately from finite exactness.
- **Sheafification.** For the inclusion of abelian sheaves into abelian presheaves,
  isolate preservation of injectives by the inclusion, its right derived functors
  as cohomology presheaves, and the computation of derived degree-zero Čech
  cohomology on presheaves. These are the inputs to the spectral sequence for a
  composite of left exact functors in the covering case.
- **Hypercover descent.** Separate the matching conditions on families over an
  object from [matching epimorphisms for simplicial sheaves](sheaf-hypercover-models/hypercover.md).
  Isolate the resolution of the free abelian sheaf on the base by the sheafified
  free abelian chains of the hypercover, Čech acyclicity of injective sheaves,
  and the comparison of the resulting row resolutions with their total complex.
  Distinguish the spectral sequence for this total complex from the one for a
  single covering.
- **Change of site and coefficients.** For sheaves of modules, compare resolution
  models of derived sections, tensor and Hom with the localized functors. Separate
  [unbounded resolution methods](../../homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/unbounded-resolution-methods.md)
  from bounded-below resolutions. For [coherent derived comparisons](../../homological-algebra/homotopy-and-derived-categories/coherent-derived-comparisons.md),
  specify which models the functors preserve and the identity and composition
  laws for changes of site, coefficients and indexing category.

## Depends on

- [Grothendieck topologies](../grothendieck-topologies-and-coverages/grothendieck-topology.md)
- [Cochain complexes](../../homological-algebra/complexes-and-homology/cochain-complex.md)
- [The derived category](../../homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)
- [Preservation of sheafification under change of coefficients](../sheafification-and-limits-of-sheaves/functorial-preservation-of-sheafification/statement.md)
- [The Čech complex of a presheaf](cech-complex-of-a-presheaf.md)
- [Free Yoneda sheaves](../sheafification-and-limits-of-sheaves/free-yoneda-sheaves/statement.md)

## Proof depends on

- [Enough injectives in diagram categories](../../homological-algebra/resolutions-and-derived-functors/derived-limits-and-cohomology-of-diagrams/enough-injectives-functor-category-of-pr.md)
- [The abelian structure on a category of sheaves](../sheafification-and-limits-of-sheaves/the-abelian-structure-on-a-category-of-sheaves/statement.md)
- [Injective objects by extension](../../homological-algebra/resolutions-and-derived-functors/projective-and-injective-resolutions/injective-objects-by-extension/statement.md)

## Sources

- The Stacks Project authors, *The Stacks Project*, revision
  `c304430680067bbf297f5de395d173e0d2e42e3a` (2026), *Cohomology on Sites*,
  [Lemma 21.9.6](https://stacks.math.columbia.edu/tag/03AU) and
  [§21.10](https://stacks.math.columbia.edu/tag/03AV), Lemmas 21.10.1–3 and 21.10.5–7;
  *Derived Categories*, [Lemma 13.22.2](https://stacks.math.columbia.edu/tag/015N) (not read; unverified).
- The Stacks Project authors, *The Stacks Project*, revision
  `c304430680067bbf297f5de395d173e0d2e42e3a` (2026), *Hypercoverings*,
  [§25.4](https://stacks.math.columbia.edu/tag/01GA), Definition 25.4.1 and Lemma 25.4.5,
  and [§25.5](https://stacks.math.columbia.edu/tag/01GU), Lemmas 25.5.1–3 (not read; unverified).
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press,
  1994, chapters 2, 5, 8 and 10 (not read; unverified).
- Sergei I. Gelfand and Yuri I. Manin, *Methods of Homological Algebra*, second edition,
  Springer, 2003, chapter III, “Derived Categories and Derived Functors” (not read; unverified).
- Nicolas Spaltenstein, [*Resolutions of unbounded complexes*](https://www.numdam.org/item/CM_1988__65_2_121_0/),
  Compositio Mathematica 65 (1988), 121–154 (not read; unverified).
