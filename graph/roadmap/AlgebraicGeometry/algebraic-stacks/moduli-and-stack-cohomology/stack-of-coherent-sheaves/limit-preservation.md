# Limit preservation for the coherent-sheaf category

Let $S$ be a scheme and let $f \colon X \to B$ be a morphism of [algebraic spaces](../../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md) over $S$ of finite presentation. In Situation [Tag 08KB](https://stacks.math.columbia.edu/tag/08KB), write $\mathcal{X}=\mathcal{C}oh_{X/B}$ for the [category fibered in groupoids](../../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md) whose objects are triples $(T,g,\mathcal{F})$, where $T$ is an $S$-scheme, $g \colon T \to B$ is an $S$-morphism, $X_T=T\times_{g,B}X$, and $\mathcal{F}$ is a [quasi-coherent](../quasi-coherent-sheaves-on-algebraic-stacks.md) $\mathcal{O}_{X_T}$-module of finite presentation, flat over $T$, with support proper over $T$.

A morphism $(T,g,\mathcal{F})\to(T',g',\mathcal{F}')$ is a pair $(h,\varphi)$, where $h\colon T\to T'$ is a morphism of schemes over $B$ with $g'\circ h=g$, and $\varphi\colon(h')^*\mathcal{F}'\to\mathcal{F}$ is an isomorphism, with $h'\colon X_T\to X_{T'}$ the base change of $h$. Let

$$
p\colon\mathcal{X}\longrightarrow(\mathrm{Sch}/S)_{\mathrm{fppf}},\qquad(T,g,\mathcal{F})\longmapsto T
$$

be the projection [functor](../../../../CategoryTheory/categories-and-functors/functor.md), and write $\mathcal{X}_T$ for its fibre category over $T$.

Assume that $B\to S$ is locally of finite presentation.

**Lemma.** The functor $p$ is [limit preserving](../../artin-and-deligne-mumford-stacks/artins-criterion-for-algebraicity-of-stacks.md) in the sense of Artin's Axioms, Definition [Tag 07XL](https://stacks.math.columbia.edu/tag/07XL). For a filtered limit $T=\lim_i T_i$ of affine schemes over $S$, the canonical functor

$$
\operatorname{colim}_i\mathcal{X}_{T_i}\longrightarrow\mathcal{X}_T
$$

is an [equivalence](../../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md).

## Expansion

Prove the statement using Limits of Spaces, Remark [Tag 05N0](https://stacks.math.columbia.edu/tag/05N0) and Lemmas [Tag 07V7](https://stacks.math.columbia.edu/tag/07V7), [Tag 08K0](https://stacks.math.columbia.edu/tag/08K0), [Tag 08K2](https://stacks.math.columbia.edu/tag/08K2).

## Depends on

- [Algebraic space as an fppf sheaf with étale presentation](../../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)
- [Characterization of categories fibered in groupoids](../../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Quasi-coherent sheaves on algebraic stacks and lisse-étale equivalence](../quasi-coherent-sheaves-on-algebraic-stacks.md)
- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Artin's criterion for algebraicity of stacks](../../artin-and-deligne-mumford-stacks/artins-criterion-for-algebraicity-of-stacks.md)
- [Equivalence of categories](../../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md)

## Proof depends on

- Limits of Spaces, Remark [Tag 05N0](https://stacks.math.columbia.edu/tag/05N0) and Lemmas [Tag 07V7](https://stacks.math.columbia.edu/tag/07V7), [Tag 08K0](https://stacks.math.columbia.edu/tag/08K0), [Tag 08K2](https://stacks.math.columbia.edu/tag/08K2).

## Sources

- The Stacks Project (commit `a04446e57ec1`, 28 July 2026), *Quot*, Situation ([Tag 08KB](https://stacks.math.columbia.edu/tag/08KB)) and Lemma ([Tag 08KD](https://stacks.math.columbia.edu/tag/08KD)).
- The Stacks Project (commit `a04446e57ec1`, 28 July 2026), *Artin's Axioms*, Definition ([Tag 07XL](https://stacks.math.columbia.edu/tag/07XL)).
