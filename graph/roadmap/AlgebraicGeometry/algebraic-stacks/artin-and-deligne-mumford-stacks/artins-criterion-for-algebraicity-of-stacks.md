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

Decompose into: (1) formal predeformation categories $\mathcal{F}_{\mathcal{X}, k, x_0}$ and Rim–Schlessinger criteria for existence of versal formal objects in groupoids; (2) algebraization of effective versal formal objects via Artin approximation over G-rings to affine finite-type neighborhoods $U_{k, x_0} \to \mathcal{X}$; (3) proof that versality at every finite-type point implies smoothness of $U_{k, x_0} \to \mathcal{X}$ when $\Delta$ is representable; (4) taking the coproduct $U = \coprod_{k, x_0} U_{k, x_0} \to \mathcal{X}$ to assemble a surjective smooth atlas; and (5) applying Artin's representability criterion for algebraic spaces to the $\underline{\mathrm{Isom}}$-functors to bootstrap from representability of $\Delta_\Delta$ to representability of $\Delta$.

## Depends on

- [Strong Rim–Schlessinger condition for algebraic stacks](rim-schlessinger-condition-for-algebraic-stacks.md)
- [Artin's representability criterion for algebraic spaces](../algebraic-spaces/artin-representability-criterion-for-algebraic-spaces.md)
- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)
- [Is Artin Stack](../fppf-stacks-atlases-and-small-sites/general-stack-geometry/is-artin-stack.md)

## Proof depends on

- [Strong Rim–Schlessinger condition for algebraic stacks](rim-schlessinger-condition-for-algebraic-stacks.md)
- [Artin's representability criterion for algebraic spaces](../algebraic-spaces/artin-representability-criterion-for-algebraic-spaces.md)
- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section ([Tag 07XJ](https://stacks.math.columbia.edu/tag/07XJ)), Lemma ([Tag 07Y4](https://stacks.math.columbia.edu/tag/07Y4)), and Proposition ([Tag 07Y5](https://stacks.math.columbia.edu/tag/07Y5)).
- M. Artin, [*Versal deformations and algebraic stacks*](https://doi.org/10.1007/BF01390174), Invent. Math. 27 (1974), Theorem 5.3, pp. 176–182.
- J. Hall and D. Rydh, [*Artin's criteria for algebraicity revisited*](https://doi.org/10.2140/ant.2019.13.749), Algebra Number Theory 13 (2019), no. 4, 749–796.
