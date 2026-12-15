# Limit preservation for the coherent-sheaf category

Let $S$ be a scheme and let $f \colon X \to B$ be a morphism of [algebraic spaces](../../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md) over $S$ of finite presentation. Write $\mathcal{X}=\mathcal{C}oh_{X/B}$ for the [category fibered in groupoids](../../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md) whose objects are triples $(T,g,\mathcal{F})$, where $T$ is an $S$-scheme, $g \colon T \to B$ is an $S$-morphism, $X_T=T\times_{g,B}X$, and $\mathcal{F}$ is a [quasi-coherent](../quasi-coherent-sheaves-on-algebraic-stacks.md) $\mathcal{O}_{X_T}$-module of finite presentation, flat over $T$, with support proper over $T$.

A morphism $(T,g,\mathcal{F})\to(T',g',\mathcal{F}')$ is a pair $(h,\varphi)$, where $h\colon T\to T'$ is a morphism of schemes over $B$ with $g'\circ h=g$, and $\varphi\colon(h')^*\mathcal{F}'\to\mathcal{F}$ is an isomorphism, with $h'\colon X_T\to X_{T'}$ the base change of $h$. Let

$$
p\colon\mathcal{X}\longrightarrow(\mathrm{Sch}/S)_{\mathrm{fppf}},\qquad(T,g,\mathcal{F})\longmapsto T
$$

be the projection [functor](../../../../CategoryTheory/categories-and-functors/functor.md), and write $\mathcal{X}_T$ for its fibre category over $T$.

Assume that $B\to S$ is locally of finite presentation.

The functor $p$ is limit preserving: for a filtered limit $T=\lim_i T_i$ of affine schemes over $S$, the canonical functor

$$
\operatorname{colim}_i\mathcal{X}_{T_i}\longrightarrow\mathcal{X}_T
$$

is an [equivalence](../../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md).

## Expansion

- Prove that an algebraic space $X$ over $S$ is locally of finite presentation over $S$ if and only if it is limit preserving as a functor $(\mathrm{Sch}/S)^{\mathrm{opp}}\to\mathrm{Set}$ (Limits of Spaces, Remark 05N0).
- Prove that the category of $\mathcal{O}_X$-modules of finite presentation on the limit $X=\lim_i X_i$ of an inverse system over a directed set of quasi-compact and quasi-separated algebraic spaces $X_i$ over $S$ with affine transition morphisms is the colimit of the categories of $\mathcal{O}_{X_i}$-modules of finite presentation (Limits of Spaces, Lemma 07V7).
- Prove that, for a morphism locally of finite presentation, flatness over the limit of the pullback of a module of finite presentation descends to some stage of the limit (Limits of Spaces, Lemma 08K0).
- Prove that, for a morphism locally of finite type, properness over the limit of the scheme theoretic support of the pullback of a finite type module descends to some stage of the limit (Limits of Spaces, Lemma 08K2).

## Depends on

- [Algebraic space as an fppf sheaf with étale presentation](../../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)
- [Characterization of categories fibered in groupoids](../../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Quasi-coherent sheaves on algebraic stacks and lisse-étale equivalence](../quasi-coherent-sheaves-on-algebraic-stacks.md)
- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Equivalence of categories](../../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md)

## Proof depends on

None.

## Sources

- The Stacks Project (commit `a04446e57ec1`, 28 July 2026), *Quot*, Situation ([Tag 08KB](https://stacks.math.columbia.edu/tag/08KB)) and Lemma ([Tag 08KD](https://stacks.math.columbia.edu/tag/08KD)).
- The Stacks Project (commit `a04446e57ec1`, 28 July 2026), *Artin's Axioms*, Definition ([Tag 07XL](https://stacks.math.columbia.edu/tag/07XL)).
