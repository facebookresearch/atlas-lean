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

- Define axiom [-1] as a set-theoretic bound: a single object of $(\mathrm{Sch}/S)_{\mathrm{fppf}}$ has size at least the number of isomorphism classes of objects, and at least the number of arrows, of $\mathcal{X}_{\operatorname{Spec}(k)}$ for every finite-type field $k$ over $S$ (The Stacks project authors, 2026, Tag 07XJ).
- Define axiom [2] as the Rim–Schlessinger property (RS) for $\mathcal{X}$: whenever a pushout $Y' = Y \amalg_X X'$ of $S$-schemes is formed from spectra $X, X', Y, Y'$ of finite-type [Artinian](../../../RingTheory/noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-ring.md) [local](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md) rings over $S$ along a closed immersion $X \hookrightarrow X'$, the restriction functor $\mathcal{X}_{Y'} \to \mathcal{X}_Y \times_{\mathcal{X}_X} \mathcal{X}_{X'}$ between fiber categories is an [equivalence](../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md) (The Stacks project authors, 2026, Definition "RS", Tag 07WP).
- Define axiom [3] as the spaces $T\mathcal{F}_{\mathcal{X}, k, x_0}$, the set of isomorphism classes of morphisms $x_0 \to x$ over $\operatorname{Spec}(k) \to \operatorname{Spec}(k[\epsilon])$ in the predeformation category $\mathcal{F}_{\mathcal{X}, k, x_0}$, and $\text{Inf}(\mathcal{F}_{\mathcal{X}, k, x_0}) = \operatorname{Ker}(\operatorname{Aut}_{\operatorname{Spec}(k[\epsilon])}(x_0') \to \operatorname{Aut}_{\operatorname{Spec}(k)}(x_0))$ with $x_0'$ the pullback of $x_0$ to $\operatorname{Spec}(k[\epsilon])$, for $k$ a field of finite type over $S$ and $x_0$ an object of $\mathcal{X}$ over $k$, being finite dimensional for every such $k$ and $x_0$ (The Stacks project authors, 2026, Tag 07WY, Section 98.8).
- Define axiom [4] as the approximation functor sending an object $x$ of $\mathcal{X}$ over $\operatorname{Spec}(R)$, with $R$ a [Noetherian](../../../RingTheory/noetherian-and-artinian-rings/noetherian-ring.md) [complete](../../../RingTheory/local-rings/adic-completion/adically-complete-module.md) local $S$-algebra and $R/\mathfrak{m}$ of finite type over $S$, to the formal object $(R, \xi_n, \xi_n \to \xi_{n+1})$ with $\xi_n = x|_{\operatorname{Spec}(R/\mathfrak{m}^n)}$, being an equivalence (The Stacks project authors, 2026, Tag 07X6, Equation 98.9.3).
- Define axiom [5] as openness of versality for both $\mathcal{X}$ and its diagonal $\Delta \colon \mathcal{X} \to \mathcal{X} \times \mathcal{X}$: $\mathcal{X}$ has this property when any object $x \in \mathcal{X}_U$ over a locally finite-type $S$-scheme $U$ that is versal at a finite-type point $u_0 \in U$ remains versal at all finite-type points of some Zariski open $U' \ni u_0$ in $U$, and a $1$-morphism $f \colon \mathcal{X} \to \mathcal{Y}$ has it when every base change $(\mathrm{Sch}/U)_{\mathrm{fppf}} \times_{\mathcal{Y}} \mathcal{X}$ along an object over such $U$ enjoys openness of versality (The Stacks project authors, 2026, Tag 07XQ, Definition 98.13.1).
- Prove that if $\mathcal{X}$ satisfies axioms [2] and [3], then for every finite type field $k$ over $S$ and object $x_0$ of $\mathcal{X}$ over $\operatorname{Spec}(k)$ the predeformation category $\mathcal{F}_{\mathcal{X}, k, x_0}$ has a versal formal object (The Stacks project authors, 2026, Tag 07XY, proof of Lemma 98.13.8).
- Prove that when $\mathcal{X}$ is limit preserving on objects and $\xi$ is an effective versal formal object whose base $\xi_1$ lies over a point $\operatorname{Spec}(k) \to S$ mapping to $s \in S$ with G-ring local ring $\mathcal{O}_{S, s}$, then $\xi$ algebraizes to an object $x$ over a finite-type $S$-scheme $U$ which is versal at a finite-type point $u_0 \in U$ of residue field $k$ (The Stacks project authors, 2026, Tag 07XH, Lemma 98.12.7).
- Prove that if moreover $\Delta$ is representable by [algebraic spaces](../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md) and $\mathcal{X}$ satisfies openness of versality, then after shrinking $U$ the morphism $x \colon (\mathrm{Sch}/U)_{\mathrm{fppf}} \to \mathcal{X}$ is smooth (The Stacks project authors, 2026, Tag 07XY, proof of Lemma 98.13.8).
- Prove that, when $\Delta$ is representable by algebraic spaces, $\mathcal{X}$ satisfies axioms [1], [2] and [3], every formal object of $\mathcal{X}$ is effective, $\mathcal{X}$ satisfies openness of versality, and $\mathcal{O}_{S, s}$ is a G-ring for every finite-type point $s \in S$, each isomorphism class $x_0$ in $\mathcal{X}_{\operatorname{Spec}(k)}$, for $k$ a finite-type field over $S$, is hit at a finite-type point $u_{k, x_0}$ (with residue field $k$) by a smooth morphism $(\mathrm{Sch}/U_{k, x_0})_{\mathrm{fppf}} \to \mathcal{X}$ from some finite-type affine $S$-scheme $U_{k, x_0}$ (The Stacks project authors, 2026, Tag 07Y4, proof of Lemma 98.17.1).
- Prove that, when $\Delta$ is representable by algebraic spaces and $\mathcal{X}$ satisfies axiom [-1] (so that the disjoint union is an object of $(\mathrm{Sch}/S)_{\mathrm{fppf}}$), forming $U = \coprod_{k, x_0} U_{k, x_0}$ yields a smooth $1$-morphism $(\mathrm{Sch}/U)_{\mathrm{fppf}} \to \mathcal{X}$ (stated without proof in The Stacks project authors, 2026, Tag 07Y4, proof of Lemma 98.17.1).
- Prove that, when $\Delta$ is representable by algebraic spaces, pulling back $(\mathrm{Sch}/U)_{\mathrm{fppf}} \to \mathcal{X}$ along any object $y$ over an affine locally finitely presented $S$-scheme $V$ gives an algebraic space $W = (\mathrm{Sch}/U)_{\mathrm{fppf}} \times_{\mathcal{X}} (\mathrm{Sch}/V)_{\mathrm{fppf}}$ whose projection $W \to V$ is smooth (The Stacks project authors, 2026, Tag 07Y4, proof of Lemma 98.17.1).
- Prove that every finite-type point of such an affine locally finitely presented $S$-scheme $V$ lies in the image of $W \to V$ (The Stacks project authors, 2026, Tag 07Y4, proof of Lemma 98.17.1).
- Prove that the combined morphism from $U = \coprod_{k, x_0} U_{k, x_0}$ to $\mathcal{X}$ is surjective (The Stacks project authors, 2026, Tag 07Y4, proof of Lemma 98.17.1).
- Prove that $\mathcal{X}$ is an algebraic stack if $\Delta$ is representable by algebraic spaces, $(\mathrm{Sch}/U)_{\mathrm{fppf}} \to \mathcal{X}$ is smooth and surjective, and $\mathcal{X}$ satisfies axiom [0] (The Stacks project authors, 2026, Tag 07Y4, proof of Lemma 98.17.1).
- Prove that, to show $\Delta \colon \mathcal{X} \to \mathcal{X} \times \mathcal{X}$ is representable by algebraic spaces, it is enough to test against affine schemes: whenever $V$ is an affine $S$-scheme locally of finite presentation and $y$ is an object of $\mathcal{X} \times \mathcal{X}$ over $V$, the [2-fibre product](../fibered-categories-and-stacks/two-fiber-products-of-stacks-in-groupoids.md) $\mathcal{Y} = \mathcal{X} \times_{\Delta, \mathcal{X} \times \mathcal{X}, y} (\mathrm{Sch}/V)_{\mathrm{fppf}}$ should be an algebraic space (The Stacks project authors, 2026, Tag 07Y5, proof of Proposition 98.17.2).
- Prove that $\mathcal{Y}$ is fibred in setoids (The Stacks project authors, 2026, Tag 07Y5, proof of Proposition 98.17.2).
- Define $Y$ as the functor $(\mathrm{Sch}/S)_{\mathrm{fppf}}^{\mathrm{opp}} \to \textit{Sets}$, $T \mapsto \operatorname{Ob}(\mathcal{Y}_T)/\cong$, of isomorphism classes of $\mathcal{Y}$ (The Stacks project authors, 2026, Tag 07Y5, proof of Proposition 98.17.2).
- Prove that the functor $Y$ is locally of finite type over $S$ and satisfies axiom [-1] (stated without proof in The Stacks project authors, 2026, Tag 07Y5, proof of Proposition 98.17.2, footnote 1).
- Prove that $Y$ satisfies axiom [0] (The Stacks project authors, 2026, Tag 07Y5, proof of Proposition 98.17.2).
- Prove that $Y$ satisfies axiom [1] (The Stacks project authors, 2026, Tag 07Y5, proof of Proposition 98.17.2).
- Prove that $Y$ satisfies axiom [2] (The Stacks project authors, 2026, Tag 07Y5, proof of Proposition 98.17.2).
- Prove that $Y$ satisfies axiom [3] (The Stacks project authors, 2026, Tag 07Y5, proof of Proposition 98.17.2).
- Prove that $Y$ satisfies axiom [4] (The Stacks project authors, 2026, Tag 07Y5, proof of Proposition 98.17.2).
- Prove that $Y$ satisfies axiom [5] (The Stacks project authors, 2026, Tag 07Y5, proof of Proposition 98.17.2).
- Prove that the diagonal $Y \to Y \times Y$ is representable by algebraic spaces (The Stacks project authors, 2026, Tag 07Y5, proof of Proposition 98.17.2).
- Conclude that $Y$ is an algebraic space by [Artin's representability criterion for algebraic spaces](../algebraic-spaces/artin-representability-criterion-for-algebraic-spaces.md) (The Stacks project authors, 2026, Tag 07Y5, proof of Proposition 98.17.2).

## Depends on

- [Characterization of categories fibered in groupoids](../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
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
- [Two-fiber products of stacks in groupoids](../fibered-categories-and-stacks/two-fiber-products-of-stacks-in-groupoids.md)
- [Algebraic space as an fppf sheaf with étale presentation](../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)
- [Local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md)
- [Noetherian ring](../../../RingTheory/noetherian-and-artinian-rings/noetherian-ring.md)
- [Adically complete modules](../../../RingTheory/local-rings/adic-completion/adically-complete-module.md)
- [Artinian ring](../../../RingTheory/noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-ring.md)
- [Equivalence of categories](../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section ([Tag 07XJ](https://stacks.math.columbia.edu/tag/07XJ)), Lemma ([Tag 07Y4](https://stacks.math.columbia.edu/tag/07Y4)), and Proposition ([Tag 07Y5](https://stacks.math.columbia.edu/tag/07Y5)).
- M. Artin, [*Versal deformations and algebraic stacks*](https://doi.org/10.1007/BF01390174), Invent. Math. 27 (1974), Theorem 5.3, pp. 176–182.
- J. Hall and D. Rydh, [*Artin's criteria for algebraicity revisited*](https://doi.org/10.2140/ant.2019.13.749), Algebra Number Theory 13 (2019), no. 4, 749–796.
- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, Definition (RS) ([Tag 07WP](https://stacks.math.columbia.edu/tag/07WP)), Section 98.8 ([Tag 07WY](https://stacks.math.columbia.edu/tag/07WY)), Equation 98.9.3 ([Tag 07X6](https://stacks.math.columbia.edu/tag/07X6)), Lemma 98.12.7 ([Tag 07XH](https://stacks.math.columbia.edu/tag/07XH)), Definition 98.13.1 ([Tag 07XQ](https://stacks.math.columbia.edu/tag/07XQ)), and Lemma 98.13.8 ([Tag 07XY](https://stacks.math.columbia.edu/tag/07XY)).
