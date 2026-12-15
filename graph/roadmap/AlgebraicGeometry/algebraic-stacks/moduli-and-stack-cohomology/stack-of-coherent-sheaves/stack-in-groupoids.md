# The coherent-sheaf category is a stack in groupoids

Let $S$ be a scheme and let $f \colon X \to B$ be a morphism of [algebraic spaces](../../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md) over $S$ of finite presentation. Write $\mathcal{X}=\mathcal{C}oh_{X/B}$ for the [category fibered in groupoids](../../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md) whose objects are triples $(T,g,\mathcal{F})$, where $T$ is an $S$-scheme, $g \colon T \to B$ is an $S$-morphism, $X_T=T\times_{g,B}X$, and $\mathcal{F}$ is a [quasi-coherent](../quasi-coherent-sheaves-on-algebraic-stacks.md) $\mathcal{O}_{X_T}$-module of finite presentation, flat over $T$, with support proper over $T$.

A morphism $(T,g,\mathcal{F})\to(T',g',\mathcal{F}')$ is a pair $(h,\varphi)$, where $h\colon T\to T'$ is a morphism of schemes over $B$ with $g'\circ h=g$, and $\varphi\colon(h')^*\mathcal{F}'\to\mathcal{F}$ is an isomorphism, with $h'\colon X_T\to X_{T'}$ the base change of $h$. Let

$$
p\colon\mathcal{X}\longrightarrow(\mathrm{Sch}/S)_{\mathrm{fppf}},\qquad(T,g,\mathcal{F})\longmapsto T
$$

be the projection [functor](../../../../CategoryTheory/categories-and-functors/functor.md), and write $\mathcal{X}_T$ for its fibre category over $T$.

The functor $p$ is a [stack in groupoids](../../../not-yet-classified/fppf-stacks/stack-in-groupoids.md) over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$.

## Expansion

- Prove that for an fpqc covering $\{T_i\to T\}$ of algebraic spaces over $S$ and an algebraic space $B$ over $S$, the set $\mathrm{Mor}_S(T,B)$ is the equalizer of the two maps from $\prod_i\mathrm{Mor}_S(T_i,B)$ to $\prod_{i,j}\mathrm{Mor}_S(T_i\times_T T_j,B)$ (Descent on Spaces, Lemma 04P2).
- Prove that every descent datum on quasi-coherent sheaves for an fpqc covering of algebraic spaces is effective, and that the functor from quasi-coherent modules to descent data is fully faithful (Descent on Spaces, Proposition 04W8).
- Prove that for morphisms $X\xrightarrow{f}Y\to Z$ of algebraic spaces with $f$ flat and surjective and a quasi-coherent $\mathcal{O}_Y$-module $\mathcal{G}$, $\mathcal{G}$ is flat over $Z$ if and only if $f^*\mathcal{G}$ is (Morphisms of Spaces, Lemma 05VY).
- Prove that a quasi-coherent module whose pullbacks along an fpqc covering are of finite presentation is of finite presentation (Descent on Spaces, Lemma 060V).
- Prove that properness of a morphism of algebraic spaces is fpqc local on the base (Descent on Spaces, Lemma 0422).
- Prove that for a flat morphism $f\colon Y\to X$ of algebraic spaces and a finite type quasi-coherent $\mathcal{O}_X$-module with scheme theoretic support $Z$, the scheme theoretic support of its pullback is $f^{-1}(Z)$ (Morphisms of Spaces, Lemma 089C).

## Depends on

- [Algebraic space as an fppf sheaf with étale presentation](../../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)
- [Characterization of categories fibered in groupoids](../../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Quasi-coherent sheaves on algebraic stacks and lisse-étale equivalence](../quasi-coherent-sheaves-on-algebraic-stacks.md)
- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Stack In Groupoids](../../../not-yet-classified/fppf-stacks/stack-in-groupoids.md)

## Proof depends on

- [Characterizations of representable diagonals for categories fibered in groupoids](../../artin-and-deligne-mumford-stacks/representable-diagonal-characterizations-for-stacks.md)
- [Representability of the diagonal of the coherent-sheaf category](representable-diagonal.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`, 28 July 2026), *Quot*, Situation ([Tag 08KB](https://stacks.math.columbia.edu/tag/08KB)) and Lemma ([Tag 08KC](https://stacks.math.columbia.edu/tag/08KC)).
