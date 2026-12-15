# Rim–Schlessinger pushout equivalence for the coherent-sheaf category

Let $S$ be a scheme and let $f \colon X \to B$ be a morphism of [algebraic spaces](../../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md) over $S$ of finite presentation. In Situation [Tag 08KB](https://stacks.math.columbia.edu/tag/08KB), write $\mathcal{X}=\mathcal{C}oh_{X/B}$ for the [category fibered in groupoids](../../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md) whose objects are triples $(T,g,\mathcal{F})$, where $T$ is an $S$-scheme, $g \colon T \to B$ is an $S$-morphism, $X_T=T\times_{g,B}X$, and $\mathcal{F}$ is a [quasi-coherent](../quasi-coherent-sheaves-on-algebraic-stacks.md) $\mathcal{O}_{X_T}$-module of finite presentation, flat over $T$, with support proper over $T$.

A morphism $(T,g,\mathcal{F})\to(T',g',\mathcal{F}')$ is a pair $(h,\varphi)$, where $h\colon T\to T'$ is a morphism of schemes over $B$ with $g'\circ h=g$, and $\varphi\colon(h')^*\mathcal{F}'\to\mathcal{F}$ is an isomorphism, with $h'\colon X_T\to X_{T'}$ the base change of $h$. Let

$$
p\colon\mathcal{X}\longrightarrow(\mathrm{Sch}/S)_{\mathrm{fppf}},\qquad(T,g,\mathcal{F})\longmapsto T
$$

be the projection [functor](../../../../CategoryTheory/categories-and-functors/functor.md), and write $\mathcal{X}_T$ for its fibre category over $T$.

Let $Z\to Z'$, $Z\to Y$, $Z'\to Y'$, and $Y\to Y'$ form a pushout square of schemes over $S$, with $Y'=Y\amalg_Z Z'$. Assume that $Z\to Z'$ is a [thickening](../../artin-and-deligne-mumford-stacks/rim-schlessinger-condition-for-algebraic-stacks.md) and $Z\to Y$ is affine, as in More on Morphisms, Lemma [Tag 07RT](https://stacks.math.columbia.edu/tag/07RT).

**Lemma.** The restriction functor

$$
\mathcal{X}_{Y'}\longrightarrow\mathcal{X}_Y\times_{\mathcal{X}_Z}\mathcal{X}_{Z'}
$$

is an [equivalence](../../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md).

## Expansion

Prove the statement using More on Morphisms, Lemma [Tag 07RT](https://stacks.math.columbia.edu/tag/07RT), Pushouts of Spaces, Lemmas [Tag 07SY](https://stacks.math.columbia.edu/tag/07SY) and [Tag 08KV](https://stacks.math.columbia.edu/tag/08KV), and Quot, Remark [Tag 08LP](https://stacks.math.columbia.edu/tag/08LP).

## Depends on

- [Algebraic space as an fppf sheaf with étale presentation](../../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)
- [Characterization of categories fibered in groupoids](../../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Quasi-coherent sheaves on algebraic stacks and lisse-étale equivalence](../quasi-coherent-sheaves-on-algebraic-stacks.md)
- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Strong Rim–Schlessinger condition for algebraic stacks](../../artin-and-deligne-mumford-stacks/rim-schlessinger-condition-for-algebraic-stacks.md)
- [Equivalence of categories](../../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md)

## Proof depends on

- More on Morphisms, Lemma [Tag 07RT](https://stacks.math.columbia.edu/tag/07RT).
- Pushouts of Spaces, Lemmas [Tag 07SY](https://stacks.math.columbia.edu/tag/07SY) and [Tag 08KV](https://stacks.math.columbia.edu/tag/08KV).
- Quot, Remark [Tag 08LP](https://stacks.math.columbia.edu/tag/08LP).

## Sources

- The Stacks Project (commit `a04446e57ec1`, 28 July 2026), *Quot*, Situation ([Tag 08KB](https://stacks.math.columbia.edu/tag/08KB)) and Lemma ([Tag 08LQ](https://stacks.math.columbia.edu/tag/08LQ)).
