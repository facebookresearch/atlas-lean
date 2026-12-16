# Artin's criterion for algebraicity of stacks

Over a locally Noetherian scheme $S$ whose local rings at finite-type points are G-rings, a category fibered in groupoids $\mathcal{X} \to (\mathrm{Sch}/S)_{\mathrm{fppf}}$ with representable diagonal (or representable double diagonal $\Delta_\Delta$) satisfying Artin's axioms `[-1]` through `[5]` is an algebraic stack.

Let $S$ be a locally Noetherian scheme such that for every finite-type point $s \in S$ the local ring $\mathcal{O}_{S, s}$ is a G-ring. Let $p \colon \mathcal{X} \to (\mathrm{Sch}/S)_{\mathrm{fppf}}$ be a category fibered in groupoids. Recall Artin's axioms (`Tag 07XJ`):

- `[-1]` the set-theoretic size bound on finite-type field points and their automorphism sets;
- `[0]` $\mathcal{X}$ is a stack in groupoids for the étale topology;
- `[1]` $\mathcal{X}$ is limit-preserving;
- `[2]` $\mathcal{X}$ satisfies the Rim–Schlessinger condition (RS);
- `[3]` the tangent spaces $T\mathcal{F}_{\mathcal{X}, k, x_0}$ and infinitesimal automorphism spaces $\operatorname{Inf}(\mathcal{F}_{\mathcal{X}, k, x_0})$ are finite-dimensional $k$-vector spaces for all finite-type fields $k$ over $S$ and $x_0 \in \operatorname{Ob}(\mathcal{X}_{\operatorname{Spec}(k)})$;
- `[4]` the formal-approximation functor is an equivalence (in particular every formal object of $\mathcal{X}$ is effective); and
- `[5]` both $\mathcal{X}$ and its diagonal $\Delta \colon \mathcal{X} \to \mathcal{X} \times_S \mathcal{X}$ satisfy openness of versality.

**Theorem (Artin's criterion for algebraic stacks).**

**Representable diagonal version (`Tag 07Y4`).** If $\Delta \colon \mathcal{X} \to \mathcal{X} \times_S \mathcal{X}$ is representable by algebraic spaces, $\mathcal{X}$ satisfies axioms `[-1]`, `[0]`, `[1]`, `[2]`, `[3]`, every formal object of $\mathcal{X}$ is effective, and $\mathcal{X}$ satisfies openness of versality, then $\mathcal{X}$ is an algebraic stack.

**Double-diagonal version (`Tag 07Y5`).** If the double diagonal $\Delta_\Delta$ is representable by algebraic spaces and $\mathcal{X}$ satisfies axioms `[-1]` through `[5]` above, then $\Delta$ is representable by algebraic spaces and $\mathcal{X}$ is an algebraic stack.

## Expansion

- Define axiom [-1] as the set-theoretic condition that the supremum of $|\operatorname{Ob}(\mathcal{X}_{\operatorname{Spec}(k)})/\cong|$ and $|\operatorname{Arrows}(\mathcal{X}_{\operatorname{Spec}(k)})|$ over finite-type fields $k$ over $S$ is at most the size of some object of $(\mathrm{Sch}/S)_{\mathrm{fppf}}$ (The Stacks project authors, 2026, Tag 07XJ).
- Define axiom [2] as $\mathcal{X}$ satisfying the Rim–Schlessinger condition (RS): for every pushout $Y' = Y \amalg_X X'$ in the category of schemes over $S$ with $X$, $X'$, $Y$, $Y'$ spectra of local Artinian rings of finite type over $S$ and $X \to X'$ (and hence $Y \to Y'$) a closed immersion, the functor of fibre categories $\mathcal{X}_{Y'} \to \mathcal{X}_Y \times_{\mathcal{X}_X} \mathcal{X}_{X'}$ is an equivalence of categories (The Stacks project authors, 2026, Definition "RS", Tag 07WP).
- Define axiom [3] as the spaces $T\mathcal{F}_{\mathcal{X}, k, x_0}$, the set of isomorphism classes of morphisms $x_0 \to x$ over $\operatorname{Spec}(k) \to \operatorname{Spec}(k[\epsilon])$ in the predeformation category $\mathcal{F}_{\mathcal{X}, k, x_0}$, and $\text{Inf}(\mathcal{F}_{\mathcal{X}, k, x_0}) = \operatorname{Ker}(\operatorname{Aut}_{\operatorname{Spec}(k[\epsilon])}(x_0') \to \operatorname{Aut}_{\operatorname{Spec}(k)}(x_0))$ with $x_0'$ the pullback of $x_0$ to $\operatorname{Spec}(k[\epsilon])$, for $k$ a field of finite type over $S$ and $x_0$ an object of $\mathcal{X}$ over $k$, being finite dimensional for every such $k$ and $x_0$ (The Stacks project authors, 2026, Section 98.8).
- Define axiom [4] as the approximation functor sending an object $x$ of $\mathcal{X}$ over $\operatorname{Spec}(R)$, with $R$ a Noetherian complete local $S$-algebra and $R/\mathfrak{m}$ of finite type over $S$, to the formal object $(R, \xi_n, \xi_n \to \xi_{n+1})$ with $\xi_n = x|_{\operatorname{Spec}(R/\mathfrak{m}^n)}$, being an equivalence (The Stacks project authors, 2026, Equation 98.9.3).
- Define axiom [5] as $\mathcal{X}$ and $\Delta \colon \mathcal{X} \to \mathcal{X} \times \mathcal{X}$ satisfying openness of versality, where $\mathcal{X}$ satisfies it if for every scheme $U$ locally of finite type over $S$, object $x$ of $\mathcal{X}$ over $U$ and finite-type point $u_0 \in U$ with $x$ versal at $u_0$ there is an open neighbourhood $u_0 \in U' \subset U$ with $x$ versal at every finite-type point of $U'$, and a $1$-morphism $f \colon \mathcal{X} \to \mathcal{Y}$ satisfies it if for every such $U$ and object $y$ of $\mathcal{Y}$ over $U$ the fibre product $(\mathrm{Sch}/U)_{\mathrm{fppf}} \times_{\mathcal{Y}} \mathcal{X}$ satisfies openness of versality (The Stacks project authors, 2026, Definition 98.13.1).
- Prove that if $\mathcal{X}$ satisfies axioms [2] and [3], then for every finite type field $k$ over $S$ and object $x_0$ of $\mathcal{X}$ over $\operatorname{Spec}(k)$ the predeformation category $\mathcal{F}_{\mathcal{X}, k, x_0}$ has a versal formal object (The Stacks project authors, 2026, Tag 07XY, proof of Lemma 98.13.8).
- Prove that an effective versal formal object $\xi$ of $\mathcal{X}$ with $\xi_1$ over $\operatorname{Spec}(k) \to S$ with image $s$, with $\mathcal{O}_{S, s}$ a G-ring and $\mathcal{X}$ limit preserving on objects, comes from an object $x$ over a scheme $U$ of finite type over $S$ that is versal at a finite type point $u_0 \in U$ with residue field $k$ (The Stacks project authors, 2026, Tag 07XH, Lemma 98.12.7).
- Prove that if moreover $\Delta$ is representable by algebraic spaces and $\mathcal{X}$ satisfies openness of versality, then after shrinking $U$ the morphism $x \colon (\mathrm{Sch}/U)_{\mathrm{fppf}} \to \mathcal{X}$ is smooth (The Stacks project authors, 2026, Tag 07XY, proof of Lemma 98.13.8).
- Prove that for every finite-type field $k$ over $S$ and every isomorphism class $x_0 \in \operatorname{Ob}(\mathcal{X}_{\operatorname{Spec}(k)})$ there exist an affine scheme $U_{k, x_0}$ of finite type over $S$ and a smooth morphism $(\mathrm{Sch}/U_{k, x_0})_{\mathrm{fppf}} \to \mathcal{X}$ taking a finite-type point $u_{k, x_0} \in U_{k, x_0}$ of residue field $k$ to $x_0$ (The Stacks project authors, 2026, Tag 07Y4, proof of Lemma 98.17.1).
- Prove that, with $\Delta$ representable by algebraic spaces, $(\mathrm{Sch}/U)_{\mathrm{fppf}} \to \mathcal{X}$ with $U = \coprod_{k, x_0} U_{k, x_0}$ is smooth (The Stacks project authors, 2026, Tag 07Y4, proof of Lemma 98.17.1).
- Prove that for every affine scheme $V$ locally of finite presentation over $S$ with $y \colon (\mathrm{Sch}/V)_{\mathrm{fppf}} \to \mathcal{X}$, the fibre product $(\mathrm{Sch}/U)_{\mathrm{fppf}} \times_{\mathcal{X}} (\mathrm{Sch}/V)_{\mathrm{fppf}}$ is an algebraic space $W$ with $W \to V$ smooth (The Stacks project authors, 2026, Tag 07Y4, proof of Lemma 98.17.1).
- Prove that for every affine $V$ locally of finite presentation over $S$, the image of $W \to V$ contains all finite-type points of $V$ (The Stacks project authors, 2026, Tag 07Y4, proof of Lemma 98.17.1).
- Prove that $(\mathrm{Sch}/U)_{\mathrm{fppf}} \to \mathcal{X}$ with $U = \coprod_{k, x_0} U_{k, x_0}$ is surjective (The Stacks project authors, 2026, Tag 07Y4, proof of Lemma 98.17.1).
- Prove that $\mathcal{X}$ is an algebraic stack if $\Delta$ is representable by algebraic spaces, $(\mathrm{Sch}/U)_{\mathrm{fppf}} \to \mathcal{X}$ is smooth and surjective, and $\mathcal{X}$ satisfies axiom [0] (The Stacks project authors, 2026, Tag 07Y4, proof of Lemma 98.17.1).
- Prove that $\Delta \colon \mathcal{X} \to \mathcal{X} \times \mathcal{X}$ is representable by algebraic spaces if $\mathcal{Y} = \mathcal{X} \times_{\Delta, \mathcal{X} \times \mathcal{X}, y} (\mathrm{Sch}/V)_{\mathrm{fppf}}$ is representable by an algebraic space for every affine $V$ locally of finite presentation over $S$ and every object $y$ of $\mathcal{X} \times \mathcal{X}$ over $V$ (The Stacks project authors, 2026, Tag 07Y5, proof of Proposition 98.17.2).
- Prove that $\mathcal{Y}$ is fibred in setoids (The Stacks project authors, 2026, Tag 07Y5, proof of Proposition 98.17.2).
- Define $Y$ as the functor $(\mathrm{Sch}/S)_{\mathrm{fppf}}^{\mathrm{opp}} \to \textit{Sets}$, $T \mapsto \operatorname{Ob}(\mathcal{Y}_T)/\cong$, of isomorphism classes of $\mathcal{Y}$ (The Stacks project authors, 2026, Tag 07Y5, proof of Proposition 98.17.2).
- Prove that the functor $Y$ is locally of finite type over $S$ and satisfies axiom [-1] (stated without proof in The Stacks project authors, 2026, Tag 07Y5, proof of Proposition 98.17.2).
- Prove that $Y$ satisfies axiom [0] (The Stacks project authors, 2026, Tag 07Y5, proof of Proposition 98.17.2).
- Prove that $Y$ satisfies axiom [1] (The Stacks project authors, 2026, Tag 07Y5, proof of Proposition 98.17.2).
- Prove that $Y$ satisfies axiom [2] (The Stacks project authors, 2026, Tag 07Y5, proof of Proposition 98.17.2).
- Prove that $Y$ satisfies axiom [3] (The Stacks project authors, 2026, Tag 07Y5, proof of Proposition 98.17.2).
- Prove that $Y$ satisfies axiom [4] (The Stacks project authors, 2026, Tag 07Y5, proof of Proposition 98.17.2).
- Prove that $Y$ satisfies axiom [5] (The Stacks project authors, 2026, Tag 07Y5, proof of Proposition 98.17.2).

## Depends on

- [Categories fibered in groupoids](../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Limit-preserving categories fibered in groupoids](limit-preserving-categories-fibered-in-groupoids.md)
- [Formal objects of a category fibered in groupoids](formal-objects-of-a-category-fibered-in-groupoids.md)
- [Strong Rim–Schlessinger condition for algebraic stacks](rim-schlessinger-condition-for-algebraic-stacks.md)
- [Artin's representability criterion for algebraic spaces](../algebraic-spaces/artin-representability-criterion-for-algebraic-spaces.md)
- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)
- [Is Artin Stack](../../not-yet-classified/general-stack-geometry/is-artin-stack.md)

## Proof depends on

- [Strong Rim–Schlessinger condition for algebraic stacks](rim-schlessinger-condition-for-algebraic-stacks.md)
- [Artin's representability criterion for algebraic spaces](../algebraic-spaces/artin-representability-criterion-for-algebraic-spaces.md)
- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section ([Tag 07XJ](https://stacks.math.columbia.edu/tag/07XJ)), Lemma ([Tag 07Y4](https://stacks.math.columbia.edu/tag/07Y4)), and Proposition ([Tag 07Y5](https://stacks.math.columbia.edu/tag/07Y5)).
- M. Artin, [*Versal deformations and algebraic stacks*](https://doi.org/10.1007/BF01390174), Invent. Math. 27 (1974), Theorem 5.3, pp. 176–182.
- J. Hall and D. Rydh, [*Artin's criteria for algebraicity revisited*](https://doi.org/10.2140/ant.2019.13.749), Algebra Number Theory 13 (2019), no. 4, 749–796.
