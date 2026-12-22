# Two-fiber products of algebraic stacks and lifting morphisms to presentations

The 2-fiber product $\mathcal{X} \times_{f, \mathcal{Z}, g} \mathcal{Y}$ of algebraic stacks over $S$ is an algebraic stack representing the 2-fiber product in the 2-category of algebraic stacks, and every 1-morphism $f \colon \mathcal{X} \to \mathcal{Y}$ lifts to a morphism between smooth scheme presentations.

Let $S$ be a scheme contained in $\mathrm{Sch}_{\mathrm{fppf}}$, and let $\mathcal{X}, \mathcal{Y}, \mathcal{Z}$ be algebraic stacks over $S$ (stacks in groupoids over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$ with diagonal representable by algebraic spaces and admitting a surjective smooth morphism from a scheme).

**Lemma.**

1. (**Closure under 2-fiber products**) For any $1$-morphisms $f \colon \mathcal{X} \to \mathcal{Z}$ and $g \colon \mathcal{Y} \to \mathcal{Z}$ of algebraic stacks over $S$, the $2$-fiber product $\mathcal{X} \times_{f, \mathcal{Z}, g} \mathcal{Y}$ is an algebraic stack over $S$ and is the $2$-fiber product in the $2$-category of algebraic stacks over $S$.
2. (**Lifting morphisms to presentations**) For any $1$-morphism $f \colon \mathcal{X} \to \mathcal{Y}$ of algebraic stacks over $S$ and any surjective smooth morphism $y \colon (\mathrm{Sch}/V)_{\mathrm{fppf}} \to \mathcal{Y}$ from a scheme $V$, there exist a scheme $U \in \operatorname{Ob}((\mathrm{Sch}/S)_{\mathrm{fppf}})$, a surjective smooth morphism $x \colon (\mathrm{Sch}/U)_{\mathrm{fppf}} \to \mathcal{X}$, and a scheme morphism $a \colon U \to V$ fitting into a $2$-commutative square $f \circ x \Rightarrow y \circ a$.

Moreover, being an algebraic stack (and being a Deligne–Mumford stack) is invariant under equivalence of categories over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$ (`Tag 03YQ`).

## Depends on

- [Two-fiber products of stacks in groupoids](../fibered-categories-and-stacks/two-fiber-products-of-stacks-in-groupoids.md)
- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)
- [Is Artin Stack](../fppf-stacks-atlases-and-small-sites/general-stack-geometry/is-artin-stack.md)
- [Smooth Atlas](../fppf-stacks-atlases-and-small-sites/general-stack-geometry/smooth-atlas.md)

## Proof depends on

- [Two-fiber products of stacks in groupoids](../fibered-categories-and-stacks/two-fiber-products-of-stacks-in-groupoids.md)
- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)
- [Étale-local representability bootstrap for algebraic spaces](../algebraic-spaces/etale-local-representability-bootstrap-for-algebraic-spaces.md)
- [Two Fibre Square](../fppf-stacks-atlases-and-small-sites/general-stack-geometry/two-fibre-square.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 04T1](https://stacks.math.columbia.edu/tag/04T1)), Lemma ([Tag 04T2](https://stacks.math.columbia.edu/tag/04T2)), and Lemma ([Tag 03YQ](https://stacks.math.columbia.edu/tag/03YQ)).
