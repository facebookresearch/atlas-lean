# Effectiveness of formal objects in the coherent-sheaf category

Let $S$ be a scheme and let $f \colon X \to B$ be a morphism of [algebraic spaces](../../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md) over $S$ of finite presentation. In Situation [Tag 08KB](https://stacks.math.columbia.edu/tag/08KB), write $\mathcal{X}=\mathcal{C}oh_{X/B}$ for the [category fibered in groupoids](../../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md) whose objects are triples $(T,g,\mathcal{F})$, where $T$ is an $S$-scheme, $g \colon T \to B$ is an $S$-morphism, $X_T=T\times_{g,B}X$, and $\mathcal{F}$ is a [quasi-coherent](../quasi-coherent-sheaves-on-algebraic-stacks.md) $\mathcal{O}_{X_T}$-module of finite presentation, flat over $T$, with support proper over $T$.

A morphism $(T,g,\mathcal{F})\to(T',g',\mathcal{F}')$ is a pair $(h,\varphi)$, where $h\colon T\to T'$ is a morphism of schemes over $B$ with $g'\circ h=g$, and $\varphi\colon(h')^*\mathcal{F}'\to\mathcal{F}$ is an isomorphism, with $h'\colon X_T\to X_{T'}$ the base change of $h$. Let

$$
p\colon\mathcal{X}\longrightarrow(\mathrm{Sch}/S)_{\mathrm{fppf}},\qquad(T,g,\mathcal{F})\longmapsto T
$$

be the projection [functor](../../../../CategoryTheory/categories-and-functors/functor.md), and write $\mathcal{X}_T$ for its fibre category over $T$.

Assume that $S$ is locally Noetherian and that $f$ is separated. Let $A$ be an $S$-algebra that is a complete local Noetherian ring, with maximal ideal $\mathfrak{m}$ and residue field $k=A/\mathfrak{m}$ of finite type over $S$.

**Lemma.** For every such $A$, the functor from objects of $\mathcal{X}$ over $\operatorname{Spec}(A)$ to [formal objects](../../artin-and-deligne-mumford-stacks/artins-criterion-for-algebraicity-of-stacks.md) over $A$, specified in Artin's Axioms, Equation ([Tag 07X6](https://stacks.math.columbia.edu/tag/07X6)), is an [equivalence](../../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md).

## Expansion

Prove the statement using Artin's Axioms, Lemma [Tag 07X8](https://stacks.math.columbia.edu/tag/07X8), and More on Morphisms of Spaces, Theorem [Tag 08BE](https://stacks.math.columbia.edu/tag/08BE), Remark [Tag 08BF](https://stacks.math.columbia.edu/tag/08BF), and Lemma [Tag 08VP](https://stacks.math.columbia.edu/tag/08VP).

## Depends on

- [Algebraic space as an fppf sheaf with étale presentation](../../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)
- [Characterization of categories fibered in groupoids](../../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Quasi-coherent sheaves on algebraic stacks and lisse-étale equivalence](../quasi-coherent-sheaves-on-algebraic-stacks.md)
- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Artin's criterion for algebraicity of stacks](../../artin-and-deligne-mumford-stacks/artins-criterion-for-algebraicity-of-stacks.md)
- [Equivalence of categories](../../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md)

## Proof depends on

- Artin's Axioms, Lemma [Tag 07X8](https://stacks.math.columbia.edu/tag/07X8).
- More on Morphisms of Spaces, Theorem [Tag 08BE](https://stacks.math.columbia.edu/tag/08BE), Remark [Tag 08BF](https://stacks.math.columbia.edu/tag/08BF), and Lemma [Tag 08VP](https://stacks.math.columbia.edu/tag/08VP).

## Sources

- The Stacks Project (commit `a04446e57ec1`, 28 July 2026), *Quot*, Situation ([Tag 08KB](https://stacks.math.columbia.edu/tag/08KB)) and Lemma ([Tag 08W9](https://stacks.math.columbia.edu/tag/08W9)).
- The Stacks Project (commit `a04446e57ec1`, 28 July 2026), *Artin's Axioms*, Equation ([Tag 07X6](https://stacks.math.columbia.edu/tag/07X6)).
