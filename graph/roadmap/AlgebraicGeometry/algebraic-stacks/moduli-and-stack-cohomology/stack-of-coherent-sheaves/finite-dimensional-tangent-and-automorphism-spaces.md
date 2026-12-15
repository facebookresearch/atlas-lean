# Finite-dimensional tangent and infinitesimal automorphism spaces for coherent sheaves

Let $S$ be a scheme and let $f \colon X \to B$ be a morphism of [algebraic spaces](../../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md) over $S$ of finite presentation. Write $\mathcal{X}=\mathcal{C}oh_{X/B}$ for the [category fibered in groupoids](../../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md) whose objects are triples $(T,g,\mathcal{F})$, where $T$ is an $S$-scheme, $g \colon T \to B$ is an $S$-morphism, $X_T=T\times_{g,B}X$, and $\mathcal{F}$ is a [quasi-coherent](../quasi-coherent-sheaves-on-algebraic-stacks.md) $\mathcal{O}_{X_T}$-module of finite presentation, flat over $T$, with support proper over $T$.

A morphism $(T,g,\mathcal{F})\to(T',g',\mathcal{F}')$ is a pair $(h,\varphi)$, where $h\colon T\to T'$ is a morphism of schemes over $B$ with $g'\circ h=g$, and $\varphi\colon(h')^*\mathcal{F}'\to\mathcal{F}$ is an isomorphism, with $h'\colon X_T\to X_{T'}$ the base change of $h$. Let

$$
p\colon\mathcal{X}\longrightarrow(\mathrm{Sch}/S)_{\mathrm{fppf}},\qquad(T,g,\mathcal{F})\longmapsto T
$$

be the projection [functor](../../../../CategoryTheory/categories-and-functors/functor.md), and write $\mathcal{X}_T$ for its fibre category over $T$.

Assume that $S$ is locally Noetherian and that $B\to S$ is locally of finite presentation. Let $k$ be a finite type field over $S$, and let $x_0=(\operatorname{Spec}(k),g_0,\mathcal{G}_0)$ be an object of $\mathcal{X}$ over $k$. Write $\mathcal{F}_{\mathcal{X},k,x_0}$ for the predeformation category of $\mathcal{X}$ at $x_0$.

**Lemma.** Its [tangent and infinitesimal automorphism spaces](../../artin-and-deligne-mumford-stacks/artins-criterion-for-algebraicity-of-stacks.md)

$$
T\mathcal{F}_{\mathcal{X},k,x_0}\qquad\text{and}\qquad\operatorname{Inf}(\mathcal{F}_{\mathcal{X},k,x_0})
$$

are finite-dimensional $k$-vector spaces.

## Expansion

- Define a locally Noetherian scheme (Properties, Definition 01OV).
- Define fields of finite type over $S$ (Artin's Axioms, Section 07T2) and the predeformation category $\mathcal{F}_{\mathcal{X},k,x_0}$ with its tangent space and infinitesimal automorphisms (Artin's Axioms, Section 07WY, and Formal Deformation Theory, Definitions 06IG and 06JF).
- Prove the statement using the source proof of Lemma [Tag 08W8](https://stacks.math.columbia.edu/tag/08W8).

## Depends on

- [Algebraic space as an fppf sheaf with étale presentation](../../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)
- [Characterization of categories fibered in groupoids](../../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Quasi-coherent sheaves on algebraic stacks and lisse-étale equivalence](../quasi-coherent-sheaves-on-algebraic-stacks.md)
- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Artin's criterion for algebraicity of stacks](../../artin-and-deligne-mumford-stacks/artins-criterion-for-algebraicity-of-stacks.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`, 28 July 2026), *Quot*, Situation ([Tag 08KB](https://stacks.math.columbia.edu/tag/08KB)) and Lemma ([Tag 08W8](https://stacks.math.columbia.edu/tag/08W8)).
- The Stacks Project (commit `a04446e57ec1`, 28 July 2026), *Artin's Axioms*, Section ([Tag 07WY](https://stacks.math.columbia.edu/tag/07WY)).
