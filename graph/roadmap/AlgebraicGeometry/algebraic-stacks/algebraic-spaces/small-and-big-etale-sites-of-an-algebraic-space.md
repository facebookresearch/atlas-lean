# Small and big étale sites of an algebraic space

The small étale site $X_{\mathrm{et}}$ of an algebraic space $X$ consists of schemes étale over $X$ with jointly surjective étale coverings, sitting inside the big étale site $(\mathrm{Spaces}/X)_{\mathrm{et}}$ of algebraic spaces over $X$.

Let $S$ be a scheme and let $X$ be an algebraic space over $S$.

**Definition (Étale coverings and sites of an algebraic space).**

1. An **étale covering** of $X$ is a family of morphisms of algebraic spaces $\{f_i \colon X_i \to X\}_{i \in I}$ over $S$ such that every $f_i$ is étale and the induced map $\coprod_{i \in I} |X_i| \to |X|$ on underlying sets of points is surjective.
2. The **big étale site** $(\mathrm{Spaces}/X)_{\mathrm{et}}$ has underlying category the category of algebraic spaces over $X$ (within a fixed big étale site $(\mathrm{Spaces}/S)_{\mathrm{et}}$) endowed with étale coverings.
3. The **small étale site** $X_{\mathrm{et}}$ (`Tag 03ED`) has objects the étale morphisms $U \to X$ from schemes $U$ and étale coverings as in $(\mathrm{Sch}/S)_{\mathrm{et}}$; the variant $X_{\mathrm{spaces},\mathrm{et}}$ (`Tag 03G0`) allows all algebraic spaces étale over $X$ and defines an equivalent topos.

The inclusion $X_{\mathrm{et}} \hookrightarrow (\mathrm{Spaces}/X)_{\mathrm{et}}$ induces the restriction functor $i_X^{-1} = \pi_{X,*}$ from big étale sheaves to small étale sheaves (`Tag 0DF4`).

## Depends on

- [Algebraic space as an fppf sheaf with étale presentation](algebraic-space-fppf-sheaf-definition.md)
- [The small étale site is subcanonical](../../grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/small-etale-site-is-subcanonical.md)
- [Grothendieck topologies](../../../CategoryTheory/sites-and-sheaves/grothendieck-topologies-and-coverages/grothendieck-topology.md)

## Proof depends on

- [Algebraic space as an fppf sheaf with étale presentation](algebraic-space-fppf-sheaf-definition.md)
- [Étale equivalence relation presentation of an algebraic space](etale-equivalence-relation-presentation-of-an-algebraic-space.md)
- [The small étale site is subcanonical](../../grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/small-etale-site-is-subcanonical.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Definitions ([Tag 03ED](https://stacks.math.columbia.edu/tag/03ED), [Tag 03G0](https://stacks.math.columbia.edu/tag/03G0), [Tag 041E](https://stacks.math.columbia.edu/tag/041E), [Tag 0DBX](https://stacks.math.columbia.edu/tag/0DBX), [Tag 0DBY](https://stacks.math.columbia.edu/tag/0DBY), and [Tag 0DF4](https://stacks.math.columbia.edu/tag/0DF4)).
- M. Olsson, [*Algebraic Spaces and Stacks*](https://doi.org/10.1090/coll/062), AMS Colloquium Publications 62, 2016, §6.2.
