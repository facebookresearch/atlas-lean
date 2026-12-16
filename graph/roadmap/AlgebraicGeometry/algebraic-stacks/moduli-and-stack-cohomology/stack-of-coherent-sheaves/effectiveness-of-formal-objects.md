# Effectiveness of formal objects in the coherent-sheaf category

Let $S$ be a scheme and let $f \colon X \to B$ be a morphism of [algebraic spaces](../../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md) over $S$ of finite presentation. Write $\mathcal{X}=\mathcal{C}oh_{X/B}$ for the [category fibered in groupoids](../../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md) whose objects are triples $(T,g,\mathcal{F})$, where $T$ is an $S$-scheme, $g \colon T \to B$ is an $S$-morphism, $X_T=T\times_{g,B}X$, and $\mathcal{F}$ is a [quasi-coherent](quasi-coherent-modules-on-an-algebraic-space.md) $\mathcal{O}_{X_T}$-module of finite presentation, flat over $T$, with support proper over $T$.

A morphism $(T,g,\mathcal{F})\to(T',g',\mathcal{F}')$ is a pair $(h,\varphi)$, where $h\colon T\to T'$ is a morphism of schemes over $B$ with $g'\circ h=g$, and $\varphi\colon(h')^*\mathcal{F}'\to\mathcal{F}$ is an isomorphism, with $h'\colon X_T\to X_{T'}$ the base change of $h$. Let

$$
p\colon\mathcal{X}\longrightarrow(\mathrm{Sch}/S)_{\mathrm{fppf}},\qquad(T,g,\mathcal{F})\longmapsto T
$$

be the projection [functor](../../../../CategoryTheory/categories-and-functors/functor.md), and write $\mathcal{X}_T$ for its fibre category over $T$.

Assume that $S$ is locally Noetherian and that $f$ is separated. Let $A$ be an $S$-algebra that is a complete local Noetherian ring, with maximal ideal $\mathfrak{m}$ and residue field $k=A/\mathfrak{m}$ of finite type over $S$.

For every such $A$, the functor from objects of $\mathcal{X}$ over $\operatorname{Spec}(A)$ to formal objects over $A$ that restricts an object to its truncations $\operatorname{Spec}(A/\mathfrak{m}^n)$ is an [equivalence](../../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md).

## Expansion

- Define a scheme $X$ to be locally Noetherian when every $x\in X$ has an affine open neighbourhood $\operatorname{Spec}(R)$ with $R$ Noetherian (The Stacks Project, Properties, Definition 01OV).
- Define a formal object $(R,\xi_n,f_n)$ of $\mathcal X$ as a Noetherian complete local $S$-algebra $R$ with $R/\mathfrak m_R$ a field of finite type over $S$, objects $\xi_n$ of $\mathcal X$ over $\operatorname{Spec}(R/\mathfrak m_R^n)$, and morphisms $f_n:\xi_n\to\xi_{n+1}$ over $\operatorname{Spec}(R/\mathfrak m_R^n)\to\operatorname{Spec}(R/\mathfrak m_R^{n+1})$ (The Stacks Project, Artin's Axioms, Section 07X3).
- Define the functor from objects $x$ of $\mathcal X$ over $\operatorname{Spec}(R)$, for $R$ as above, to formal objects by sending $x$ to its restrictions $x|_{\operatorname{Spec}(R/\mathfrak m_R^n)}$ with the induced morphisms (The Stacks Project, Artin's Axioms, Section 07X3, Equation 07X6).
- Prove that for an algebraic stack over a locally Noetherian scheme $S$ this functor is an equivalence for every such $A$ (The Stacks Project, Artin's Axioms, Lemma 07X8).
- Prove Grothendieck's existence theorem for algebraic spaces: for $X$ separated and of finite type over a Noetherian ring $A$ complete with respect to an ideal $I$, coherent $\mathcal{O}_X$-modules with support proper over $A$ are equivalent to compatible systems of such modules on the $X\times_{\operatorname{Spec}(A)}\operatorname{Spec}(A/I^n)$ (More on Morphisms of Spaces, Theorem 08BE, in the setting of Remark 08BF).
- Prove that for $X$ locally of finite presentation over a Noetherian ring $A$ and a coherent $\mathcal{O}_X$-module whose pullbacks to $X\times_{\operatorname{Spec}(A)}\operatorname{Spec}(A/I^n)$ are flat over $A/I^n$ for all $n$, the open locus where the module is flat over $\operatorname{Spec}(A)$ contains the inverse image of $V(I)$ (More on Morphisms of Spaces, Lemma 08VP).

## Depends on

- [Algebraic space as an fppf sheaf with étale presentation](../../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)
- [Characterization of categories fibered in groupoids](../../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Equivalence of categories](../../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md)
- [Quasi-coherent modules on an algebraic space](quasi-coherent-modules-on-an-algebraic-space.md)

## Proof depends on

None.

## Sources

- The Stacks Project (commit `a04446e57ec1`, 28 July 2026), *Quot*, Situation ([Tag 08KB](https://stacks.math.columbia.edu/tag/08KB)) and Lemma ([Tag 08W9](https://stacks.math.columbia.edu/tag/08W9)).
- The Stacks Project (commit `a04446e57ec1`, 28 July 2026), *Artin's Axioms*, Equation ([Tag 07X6](https://stacks.math.columbia.edu/tag/07X6)).
