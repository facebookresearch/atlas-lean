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

- [Zero belongs to the finite square-trace domain](zero-in-finite-trace-domain.md).
- [Adjoints preserve the finite square-trace domain](star-in-finite-trace-domain.md).
- [Complex scalars preserve the finite square-trace domain](scale-in-finite-trace-domain.md).
- [Sums preserve the finite square-trace domain](add-in-finite-trace-domain.md).
- [Left multiplication preserves the finite square-trace domain](left-multiply-in-finite-trace-domain.md).
- [The norm-closed finite trace ideal is closed](finite-trace-ideal-is-closed.md).
- [Left multiplication preserves the closed finite trace ideal](left-multiply-in-finite-trace-ideal.md).
- [Right multiplication preserves the closed finite trace ideal](right-multiply-in-finite-trace-ideal.md).
- [Positive elements are the squares of positive elements](../../banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/nonneg-iff-exists-nonneg-and-eq-mul-self.md).
- [Closed two-sided star ideal](../../ideals-multipliers-and-extensions/ideal-quotient/closed-star-ideal.md).
- [C*-algebra quotient by a closed ideal](../../ideals-multipliers-and-extensions/ideal-quotient/quotient-cstar-algebra.md).
- [Projection onto a closed C*-quotient](../../ideals-multipliers-and-extensions/ideal-quotient/quotient-map.md).

## Expansion

The required ideal properties are that $I_\tau$ is a closed two-sided star ideal and that each of its positive elements has a positive square root in $I_\tau$.

## Sources

- ATLAS, [Extended traces and their finite square-trace domains](extended-trace-and-finite-domain.md) and [Finite positive domain of a weight](../../representations-and-states/weight/finite-positive-elements.md), for the definitions only. The closure identity is derived here.
