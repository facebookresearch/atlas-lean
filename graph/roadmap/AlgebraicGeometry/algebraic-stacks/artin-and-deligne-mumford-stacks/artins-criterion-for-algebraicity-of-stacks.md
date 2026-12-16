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

- Define axiom [-1] as the set-theoretic condition that the supremum of $|\operatorname{Ob}(\mathcal{X}_{\operatorname{Spec}(k)})/\cong|$ and $|\operatorname{Arrows}(\mathcal{X}_{\operatorname{Spec}(k)})|$ over finite-type fields $k$ over $S$ is at most the size of some object of $(\mathrm{Sch}/S)_{\mathrm{fppf}}$ (The Stacks Project, Artin's Axioms, Tag 07XJ).
- Define axiom [0] as $\mathcal{X}$ being a stack in groupoids for the étale topology (The Stacks Project, Artin's Axioms, Tag 07XJ).
- Define axiom [1] as $\mathcal{X}$ being limit preserving (The Stacks Project, Artin's Axioms, Tag 07XJ).
- Define axiom [2] as $\mathcal{X}$ satisfying the Rim–Schlessinger condition (RS) (The Stacks Project, Artin's Axioms, Tag 07XJ).
- Define axiom [3] as the spaces $T\mathcal{F}_{\mathcal{X}, k, x_0}$ and $\text{Inf}(\mathcal{F}_{\mathcal{X}, k, x_0})$ being finite dimensional for every $k$ and $x_0$ (The Stacks Project, Artin's Axioms, Tag 07XJ).
- Define axiom [4] as the approximation functor being an equivalence (The Stacks Project, Artin's Axioms, Tag 07XJ).
- Define axiom [5] as $\mathcal{X}$ and $\Delta \colon \mathcal{X} \to \mathcal{X} \times \mathcal{X}$ satisfying openness of versality (The Stacks Project, Artin's Axioms, Tag 07XJ).
- Prove that for every finite-type field $k$ over $S$ and every isomorphism class $x_0 \in \operatorname{Ob}(\mathcal{X}_{\operatorname{Spec}(k)})$ there exist an affine scheme $U_{k, x_0}$ of finite type over $S$ and a smooth morphism $(\mathrm{Sch}/U_{k, x_0})_{\mathrm{fppf}} \to \mathcal{X}$ taking a finite-type point $u_{k, x_0} \in U_{k, x_0}$ of residue field $k$ to $x_0$ (The Stacks Project, Artin's Axioms, proof of Lemma 07Y4).
- Prove that $(\mathrm{Sch}/U)_{\mathrm{fppf}} \to \mathcal{X}$ with $U = \coprod_{k, x_0} U_{k, x_0}$ is smooth (The Stacks Project, Artin's Axioms, proof of Lemma 07Y4).
- Prove that for every affine scheme $V$ locally of finite presentation over $S$ with $y \colon (\mathrm{Sch}/V)_{\mathrm{fppf}} \to \mathcal{X}$, the fibre product $(\mathrm{Sch}/U)_{\mathrm{fppf}} \times_{\mathcal{X}} (\mathrm{Sch}/V)_{\mathrm{fppf}}$ is an algebraic space $W$ with $W \to V$ smooth (The Stacks Project, Artin's Axioms, proof of Lemma 07Y4).
- Prove that for every affine $V$ locally of finite presentation over $S$, the image of $W \to V$ contains all finite-type points of $V$ (The Stacks Project, Artin's Axioms, proof of Lemma 07Y4).
- Prove that $(\mathrm{Sch}/U)_{\mathrm{fppf}} \to \mathcal{X}$ with $U = \coprod_{k, x_0} U_{k, x_0}$ is surjective (The Stacks Project, Artin's Axioms, proof of Lemma 07Y4).
- Prove that $\mathcal{X}$ is an algebraic stack if $(\mathrm{Sch}/U)_{\mathrm{fppf}} \to \mathcal{X}$ is smooth and surjective and $\mathcal{X}$ satisfies axiom [0] (The Stacks Project, Artin's Axioms, proof of Lemma 07Y4).
- Prove that $\Delta \colon \mathcal{X} \to \mathcal{X} \times \mathcal{X}$ is representable by algebraic spaces if $\mathcal{Y} = \mathcal{X} \times_{\Delta, \mathcal{X} \times \mathcal{X}, y} (\mathrm{Sch}/V)_{\mathrm{fppf}}$ is representable by an algebraic space for every affine $V$ locally of finite presentation over $S$ and every object $y$ of $\mathcal{X} \times \mathcal{X}$ over $V$ (The Stacks Project, Artin's Axioms, proof of Proposition 07Y5).
- Prove that the algebraic space $Y$ representing $\mathcal{Y}$ is locally of finite type over $S$ and satisfies axiom [-1] (stated without proof in The Stacks Project, Artin's Axioms, proof of Proposition 07Y5).
- Prove that $\mathcal{Y}$ is fibred in setoids (The Stacks Project, Artin's Axioms, proof of Proposition 07Y5).
- Define $Y$ as the functor $(\mathrm{Sch}/S)_{\mathrm{fppf}}^{\mathrm{opp}} \to \textit{Sets}$, $T \mapsto \operatorname{Ob}(\mathcal{Y}_T)/\cong$, of isomorphism classes of $\mathcal{Y}$ (The Stacks Project, Artin's Axioms, proof of Proposition 07Y5).
- Prove that $Y$ satisfies axiom [0] (The Stacks Project, Artin's Axioms, proof of Proposition 07Y5).
- Prove that $Y$ satisfies axiom [1] (The Stacks Project, Artin's Axioms, proof of Proposition 07Y5).
- Prove that $Y$ satisfies axiom [2] (The Stacks Project, Artin's Axioms, proof of Proposition 07Y5).
- Prove that $Y$ satisfies axiom [3] (The Stacks Project, Artin's Axioms, proof of Proposition 07Y5).
- Prove that $Y$ satisfies axiom [4] (The Stacks Project, Artin's Axioms, proof of Proposition 07Y5).
- Prove that $Y$ satisfies axiom [5] (The Stacks Project, Artin's Axioms, proof of Proposition 07Y5).
- Prove that $\mathcal{X}$ is an algebraic stack if $\Delta$ is representable by algebraic spaces (The Stacks Project, Artin's Axioms, proof of Proposition 07Y5).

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
