# Strong formal effectiveness implies openness of versality

Let $S$ be a locally Noetherian scheme and let $\mathcal{X}$ be a [category fibered in groupoids](../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md) over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$. Assume:

1. the diagonal $\Delta\colon\mathcal{X}\to\mathcal{X}\times\mathcal{X}$ is [representable by algebraic spaces](representable-diagonal-characterizations-for-stacks.md);
2. $\mathcal{X}$ has the [strong Rim–Schlessinger condition $(\mathrm{RS}^*)$](rim-schlessinger-condition-for-algebraic-stacks.md);
3. $\mathcal{X}$ is limit preserving; and
4. for every affine open $\operatorname{Spec}(\Lambda)\subset S$, every inverse system $(R_n)$ of $\Lambda$-algebras with surjective transition maps such that $\operatorname{Ker}(R_m\to R_n)$ is an ideal of square zero for all $m\geq n$, and every system $(\xi_n)$ of objects of $\mathcal{X}$ lying over the system $(\operatorname{Spec}(R_n))$, there is an object $\xi$ of $\mathcal{X}$ over $\operatorname{Spec}(\lim_n R_n)$ whose restriction to $\operatorname{Spec}(R_n)$ gives the system $(\xi_n)$.

Then $\mathcal{X}$ satisfies openness of versality.

## Expansion

- Define a scheme $X$ to be locally Noetherian when every $x\in X$ has an affine open neighbourhood $\operatorname{Spec}(R)$ with $R$ Noetherian (The Stacks Project, Properties, Definition 01OV).
- Define a category $\mathcal X$ fibred in groupoids over $(\mathit{Sch}/S)_{fppf}$ to be limit preserving when for every affine scheme $T=\lim_iT_i$ over $S$ that is a limit of a directed inverse system of affine schemes $T_i$ over $S$ the functor $\operatorname{colim}_i\mathcal X_{T_i}\to\mathcal X_T$ of fibre categories is an equivalence (The Stacks Project, Artin's Axioms, Definition 07XL).
- Define $\mathcal X$ to satisfy openness of versality when for every scheme $U$ locally of finite type over $S$, every object $x$ of $\mathcal X$ over $U$ and every finite type point $u_0\in U$ at which $x$ is versal, there is an open neighbourhood $U'\subseteq U$ of $u_0$ such that $x$ is versal at every finite type point of $U'$ (The Stacks Project, Artin's Axioms, Definition 07XQ).
- Prove that if the diagonal of $\mathcal{X}$ is representable by algebraic spaces, $\mathcal{X}$ has $(\mathrm{RS}^*)$ and is limit preserving, and an object $x$ over a scheme $U$ of finite type over $S$ is versal at a finite type point $u_0$, then $x$ is versal at every finite type point specializing to $u_0$ (The Stacks Project, Artin's Axioms, Lemma 0G2K).
- Prove that an infinite dense subset of a Noetherian scheme contains a countable subset that is dense in the scheme (The Stacks Project, Properties, Lemma 0G2F).
- Prove that for a subset $T$ of a Noetherian scheme, the points of $T$ with no nontrivial generization in $T$ have no specializations among themselves, every point of $T$ is a specialization of one of them, and their closure equals the closure of $T$ (The Stacks Project, Properties, Lemma 0G2R).
- Prove that if $\mathcal{X}$ has $(\mathrm{RS}^*)$, $x$ lies over an affine scheme $U$ of finite type over $S$, and $u_1,u_2,\ldots$ are finite type points of $U$ with no specializations among them at which $x$ is not versal, then there are first order thickenings $U\to U_1\to U_2\to\cdots$ with $\ker(\mathcal{O}_{U_n}\to\mathcal{O}_{U_{n-1}})\cong\kappa(u_n)$ and objects $x\to x_1\to x_2\to\cdots$ over them such that no restriction of $x_n$ to a neighbourhood of $u_n$ maps back to $x$ compatibly with $x\to x_n$ (The Stacks Project, Artin's Axioms, Lemma 0G2S).
- Prove that if the diagonal of $\mathcal{X}$ is representable by algebraic spaces and locally of finite type, $\mathcal{X}$ has the Rim–Schlessinger condition, and $x$ over $U$ is versal at $u_0$, then for every object $y$ over a scheme $V$ locally of finite type over $S$ the algebraic space representing $(\mathrm{Sch}/U)_{\mathrm{fppf}}\times_{x,\mathcal{X},y}(\mathrm{Sch}/V)_{\mathrm{fppf}}$ is smooth over $V$ at every finite type point over $u_0$ (The Stacks Project, Artin's Axioms, Lemma 0CXM).
- Prove that a morphism of algebraic spaces is smooth if and only if it is locally of finite presentation and formally smooth (More on Morphisms of Spaces, Lemma 04AM).

## Depends on

- [Characterization of categories fibered in groupoids](../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)
- [Strong Rim–Schlessinger condition for algebraic stacks](rim-schlessinger-condition-for-algebraic-stacks.md)

## Proof depends on

None.

## Sources

- The Stacks Project (commit `a04446e57ec1`, 28 July 2026), *Artin's Axioms*, Lemma ([Tag 0CXU](https://stacks.math.columbia.edu/tag/0CXU)).
