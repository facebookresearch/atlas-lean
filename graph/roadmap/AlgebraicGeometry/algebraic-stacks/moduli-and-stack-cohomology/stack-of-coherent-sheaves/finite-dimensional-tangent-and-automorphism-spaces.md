# Finite-dimensional tangent and infinitesimal automorphism spaces for coherent sheaves

Let $S$ be a scheme and let $f \colon X \to B$ be a morphism of [algebraic spaces](../../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md) over $S$ of finite presentation. Write $\mathcal{X}=\mathcal{C}oh_{X/B}$ for the [category fibered in groupoids](../../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md) whose objects are triples $(T,g,\mathcal{F})$, where $T$ is an $S$-scheme, $g \colon T \to B$ is an $S$-morphism, $X_T=T\times_{g,B}X$, and $\mathcal{F}$ is a [quasi-coherent](quasi-coherent-modules-on-an-algebraic-space.md) $\mathcal{O}_{X_T}$-module of finite presentation, flat over $T$, with support proper over $T$.

A morphism $(T,g,\mathcal{F})\to(T',g',\mathcal{F}')$ is a pair $(h,\varphi)$, where $h\colon T\to T'$ is a morphism of schemes over $B$ with $g'\circ h=g$, and $\varphi\colon(h')^*\mathcal{F}'\to\mathcal{F}$ is an isomorphism, with $h'\colon X_T\to X_{T'}$ the base change of $h$. Let

$$
p\colon\mathcal{X}\longrightarrow(\mathrm{Sch}/S)_{\mathrm{fppf}},\qquad(T,g,\mathcal{F})\longmapsto T
$$

be the projection [functor](../../../../CategoryTheory/categories-and-functors/functor.md), and write $\mathcal{X}_T$ for its fibre category over $T$.

Assume that $S$ is locally Noetherian and that $B\to S$ is locally of finite presentation. Let $k$ be a finite type field over $S$, and let $x_0=(\operatorname{Spec}(k),g_0,\mathcal{G}_0)$ be an object of $\mathcal{X}$ over $k$. Write $\mathcal{F}_{\mathcal{X},k,x_0}$ for the predeformation category of $\mathcal{X}$ at $x_0$.

Its tangent and infinitesimal automorphism spaces

$$
T\mathcal{F}_{\mathcal{X},k,x_0}\qquad\text{and}\qquad\operatorname{Inf}(\mathcal{F}_{\mathcal{X},k,x_0})
$$

are finite-dimensional $k$-vector spaces.

## Expansion

- Define a scheme $X$ to be locally Noetherian when every $x\in X$ has an affine open neighbourhood $\operatorname{Spec}(R)$ with $R$ Noetherian (The Stacks Project, Properties, Definition 01OV).
- Define a field of finite type over $S$ as a field $k$ with a morphism $\operatorname{Spec}(k)\to S$ of finite type (The Stacks Project, Artin's Axioms, Section 07T2).
- Define, for an object $x_0$ of $\mathcal X$ over $\operatorname{Spec}(k)$, the predeformation category $\mathcal F_{\mathcal X,k,x_0}$ whose objects are the morphisms $x_0\to x$ of $\mathcal X$ with $x$ over $\operatorname{Spec}(A)$ for an Artinian local ring $A$ with residue field $k$ through which $\operatorname{Spec}(k)\to S$ factors, and whose morphisms $(x_0\to x)\to(x_0\to x')$ are the morphisms $x'\to x$ under $x_0$ (The Stacks Project, Artin's Axioms, Section 07T2).
- Define the tangent space $T\mathcal F_{\mathcal X,k,x_0}$ as the set of isomorphism classes of morphisms $x_0\to x$ lying over $\operatorname{Spec}(k)\to\operatorname{Spec}(k[\epsilon])$ (The Stacks Project, Artin's Axioms, Section 07WY, with Formal Deformation Theory, Definition 06IG).
- Define the infinitesimal automorphisms $\operatorname{Inf}(\mathcal F_{\mathcal X,k,x_0})$ as the kernel of $\operatorname{Aut}_{\operatorname{Spec}(k[\epsilon])}(x_0')\to\operatorname{Aut}_{\operatorname{Spec}(k)}(x_0)$, where $x_0'$ is the pullback of $x_0$ to $\operatorname{Spec}(k[\epsilon])$ (The Stacks Project, Artin's Axioms, Section 07WY, with Formal Deformation Theory, Definition 06JQ).
- Prove that if a category fibred in groupoids over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$ satisfies the Rim–Schlessinger condition, each of its predeformation categories is a deformation category (The Stacks Project, Artin's Axioms, Lemma 07WU).
- Prove that $(T,g,\mathcal{F})\mapsto(T,g)$ is a $1$-morphism from $\mathcal{C}oh_{X/B}$ to the stack in sets of $B$, and that its $2$-fibre product with the morphism induced by any $B'\to B$ is $\mathcal{C}oh_{X'/B'}$ for $X'=X\times_B B'$ (The Stacks Project, Quot, Remark 08LP).
- Prove that for $1$-morphisms $\mathcal{X}\to\mathcal{Y}\leftarrow\mathcal{Z}$ of categories fibred in groupoids satisfying the Rim–Schlessinger condition, the infinitesimal automorphism spaces and tangent spaces of $\mathcal{X}$, $\mathcal{Y}$, $\mathcal{Z}$ and $\mathcal{X}\times_{\mathcal{Y}}\mathcal{Z}$ at compatible objects over a field of finite type fit in a six-term exact sequence (The Stacks Project, Artin's Axioms, Lemma 07X2).
- Prove that an algebraic stack with a smooth surjective morphism from a scheme locally of finite type over $S$ has finite-dimensional tangent spaces and infinitesimal automorphism spaces (The Stacks Project, Artin's Axioms, Lemma 07X1).
- Prove that for a cartesian square of algebraic spaces over a first order thickening $T\to T'$ and an $\mathcal{O}_{X'}$-module $\mathcal{F}'$ flat over $T'$, $\mathcal{F}'$ is quasi-coherent of finite presentation if and only if its pullback to $X$ is (The Stacks Project, Quot, Lemma 08W7).
- Prove that a flat lift of a module along a first order thickening exists exactly when an obstruction class in $\mathrm{Ext}^2$ vanishes, that the lifts then form a principal homogeneous space under $\mathrm{Ext}^1$, and that the automorphisms of a lift restricting to the identity form $\mathrm{Ext}^0$ (The Stacks Project, Deformation Theory, Lemma 08VW).
- Prove that for a proper algebraic space $X$ over a Noetherian ring $A$, $L$ in $D^+_{\mathit{Coh}}(\mathcal{O}_X)$ and $K$ in $D^-_{\mathit{Coh}}(\mathcal{O}_X)$, the $A$-modules $\mathrm{Ext}^n_{\mathcal{O}_X}(K,L)$ are finite (Derived Categories of Spaces, Lemma 0D0T).

## Depends on

- [Algebraic space as an fppf sheaf with étale presentation](../../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)
- [Characterization of categories fibered in groupoids](../../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Quasi-coherent modules on an algebraic space](quasi-coherent-modules-on-an-algebraic-space.md)

## Proof depends on

- [Rim–Schlessinger pushout equivalence for the coherent-sheaf category](rim-schlessinger-pushout-equivalence.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`, 28 July 2026), *Quot*, Situation ([Tag 08KB](https://stacks.math.columbia.edu/tag/08KB)) and Lemma ([Tag 08W8](https://stacks.math.columbia.edu/tag/08W8)).
- The Stacks Project (commit `a04446e57ec1`, 28 July 2026), *Artin's Axioms*, Section ([Tag 07WY](https://stacks.math.columbia.edu/tag/07WY)).
