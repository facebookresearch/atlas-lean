# The positive cone of the finite trace ideal

Let $A$ be a possibly nonunital complex C*-algebra with its star order, and write $A_+$ for its positive cone. Let $\tau:A_+\to[0,+\infty]$ be an [extended trace](extended-trace-and-finite-domain.md), lower semicontinuous in the norm topology. Write $I_\tau$ for the norm closure in $A$ of $\{x\in A:\tau(x^*x)<+\infty\}$.

The closure of the finite positive domain in the relative norm topology of $A_+$ is exactly the positive part of $I_\tau$:

$$
\overline{\{a\in A_+:\tau(a)<+\infty\}}^{\,A_+}=A_+\cap I_\tau.
$$

No density assumption or additive idempotence of $\tau$ is required.

## Depends on

- [Extended traces and their finite square-trace domains](extended-trace-and-finite-domain.md).
- [Finite positive domain of a weight](../../representations-and-states/weight/finite-positive-elements.md).

## Proof depends on

- [Zero belongs to the finite square-trace domain](zero-in-finite-trace-domain.md), for $0\in D_\tau$.
- [Adjoints preserve the finite square-trace domain](star-in-finite-trace-domain.md), for $D_\tau^*\subseteq D_\tau$, hence $I_\tau^*\subseteq I_\tau$ by continuity of the involution.
- [Complex scalars preserve the finite square-trace domain](scale-in-finite-trace-domain.md), for closure of $D_\tau$ under complex scalars.
- [Sums preserve the finite square-trace domain](add-in-finite-trace-domain.md), for closure of $D_\tau$ under sums; with the two previous items, $D_\tau$ and its closure $I_\tau$ are complex subspaces.
- [Left multiplication preserves the finite square-trace domain](left-multiply-in-finite-trace-domain.md), for $b\cdot b\in D_\tau$ when $b\in D_\tau$.
- [The norm-closed finite trace ideal is closed](finite-trace-ideal-is-closed.md), for norm closedness of $I_\tau$.
- [Left multiplication preserves the closed finite trace ideal](left-multiply-in-finite-trace-ideal.md), for $AI_\tau\subseteq I_\tau$.
- [Right multiplication preserves the closed finite trace ideal](right-multiply-in-finite-trace-ideal.md), for $I_\tau A\subseteq I_\tau$.
- [Positive elements are the squares of positive elements](../../banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/nonneg-iff-exists-nonneg-and-eq-mul-self.md), for a positive $b$ with $b^2=a$ for each positive $a$.
- [Closed two-sided star ideal](../../ideals-multipliers-and-extensions/ideal-quotient/closed-star-ideal.md), for the structure that the items above give $I_\tau$.
- [C*-algebra quotient by a closed ideal](../../ideals-multipliers-and-extensions/ideal-quotient/quotient-cstar-algebra.md), for $A/I_\tau$ as a C*-algebra.
- [Projection onto a closed C*-quotient](../../ideals-multipliers-and-extensions/ideal-quotient/quotient-map.md), for the quotient map $\pi$ as a star-algebra homomorphism.
- The C*-identity $\|y^*y\|=\|y\|^2$ (plain text; Mathlib, `CStarRing.norm_star_mul_self`), positivity of $x^*x$ in the star order (plain text; Mathlib, `star_mul_self_nonneg`), continuity of multiplication and of the involution (plain text; Mathlib, `continuous_mul`, `continuous_star`), the closure of a subspace being a subspace (plain text; Mathlib, `Submodule.topologicalClosure`).
- The quotient map onto $A/I_\tau$ kills exactly the elements of $I_\tau$, for a closed star ideal of a nonunital C*-algebra (main, `ClosedStarIdeal.quotientMap_eq_zero_iff`), and a positive element is self-adjoint (Mathlib, `IsSelfAdjoint.of_nonneg`), for the positive square root $b$.
- [A continuous map sends the closure of a set into the closure of its image](../../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-image-of-closure.md), for $I_\tau^*\subseteq I_\tau$: the involution is continuous and maps $D_\tau$ into $D_\tau$, so it maps the closure into the closure.
- A closed set meets a subtype in a closed set (Mathlib, `IsClosed.preimage_val`), and the closure is the least closed superset (Mathlib, `closure_minimal`), for the forward inclusion into the closed set $I_\tau\cap A_+$; a point of a closure is a limit of a sequence from the set (Mathlib, `mem_closure_iff_seq_limit`), for the reverse approximation $d_n\to\sqrt a$.

## Expansion

- Formalize the statement.

## Sources

- ATLAS, [Extended traces and their finite square-trace domains](extended-trace-and-finite-domain.md) and [Finite positive domain of a weight](../../representations-and-states/weight/finite-positive-elements.md), for the definitions only. The closure identity is derived here.
