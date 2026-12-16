# Rim–Schlessinger pushout equivalence for the coherent-sheaf category

Let $S$ be a scheme and let $f \colon X \to B$ be a morphism of [algebraic spaces](../../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md) over $S$ of finite presentation. Write $\mathcal{X}=\mathcal{C}oh_{X/B}$ for the [category fibered in groupoids](../../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md) whose objects are triples $(T,g,\mathcal{F})$, where $T$ is an $S$-scheme, $g \colon T \to B$ is an $S$-morphism, $X_T=T\times_{g,B}X$, and $\mathcal{F}$ is a [quasi-coherent](quasi-coherent-modules-on-an-algebraic-space.md) $\mathcal{O}_{X_T}$-module of finite presentation, flat over $T$, with support proper over $T$.

A morphism $(T,g,\mathcal{F})\to(T',g',\mathcal{F}')$ is a pair $(h,\varphi)$, where $h\colon T\to T'$ is a morphism of schemes over $B$ with $g'\circ h=g$, and $\varphi\colon(h')^*\mathcal{F}'\to\mathcal{F}$ is an isomorphism, with $h'\colon X_T\to X_{T'}$ the base change of $h$. Let

$$
p\colon\mathcal{X}\longrightarrow(\mathrm{Sch}/S)_{\mathrm{fppf}},\qquad(T,g,\mathcal{F})\longmapsto T
$$

be the projection [functor](../../../../CategoryTheory/categories-and-functors/functor.md), and write $\mathcal{X}_T$ for its fibre category over $T$.

Let $Z\to Z'$, $Z\to Y$, $Z'\to Y'$, and $Y\to Y'$ form a pushout square of schemes over $S$, with $Y'=Y\amalg_Z Z'$. Assume that $Z\to Z'$ is a thickening and $Z\to Y$ is affine.

The restriction functor

$$
\mathcal{X}_{Y'}\longrightarrow\mathcal{X}_Y\times_{\mathcal{X}_Z}\mathcal{X}_{Z'}
$$

is an [equivalence](../../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md).

## Expansion

- Define a scheme $X'$ to be a thickening of a scheme $X$ when $X$ is a closed subscheme of $X'$ with the same underlying topological space (The Stacks Project, More on Morphisms, Definition 04EX).
- Define a thickening $X\subseteq X'$ to be first order when the ideal sheaf $\mathcal I\subseteq\mathcal O_{X'}$ defining $X$ satisfies $\mathcal I^2=0$ (The Stacks Project, More on Morphisms, Definition 04EX).
- Prove that the pushout in schemes of a thickening along an affine morphism of schemes over $S$ is also a pushout in algebraic spaces over $S$ (Pushouts of Spaces, Lemma 07SY).
- Prove that for a pushout $Y'=Y\amalg_X X'$ of algebraic spaces along a thickening $X\to X'$ and an affine morphism $X\to Y$, and a morphism $V'\to Y'$, quasi-coherent $\mathcal{O}_{V'}$-modules flat over $Y'$ are equivalent to triples of flat quasi-coherent modules on $Y\times_{Y'}V'$ and $X'\times_{Y'}V'$ with an isomorphism of their pullbacks to $X\times_{Y'}V'$, compatibly with finite type and finite presentation (Pushouts of Spaces, Lemma 08KV).
- Prove that $(T,g,\mathcal{F})\mapsto(T,g)$ is a $1$-morphism from $\mathcal{C}oh_{X/B}$ to the stack in sets of $B$, and that its $2$-fibre product with the morphism induced by any $B'\to B$ is $\mathcal{C}oh_{X'/B'}$ for $X'=X\times_B B'$ (The Stacks Project, Quot, Remark 08LP).

## Depends on

- [Algebraic space as an fppf sheaf with étale presentation](../../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)
- [Characterization of categories fibered in groupoids](../../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Equivalence of categories](../../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md)
- [Quasi-coherent modules on an algebraic space](quasi-coherent-modules-on-an-algebraic-space.md)

## Proof depends on

- [Strong Rim–Schlessinger condition for algebraic stacks](../../artin-and-deligne-mumford-stacks/rim-schlessinger-condition-for-algebraic-stacks.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`, 28 July 2026), *Quot*, Situation ([Tag 08KB](https://stacks.math.columbia.edu/tag/08KB)) and Lemma ([Tag 08LQ](https://stacks.math.columbia.edu/tag/08LQ)).
