# Bounded annihilators of powers in $L^1[0,1]$

Let $(\lambda_k)_{k\ge1}$ be distinct real numbers greater than $-1$. Work with real functions and Lebesgue measure on $[0,1]$. The following are equivalent:

1. The real linear span of the functions $x\mapsto x^{\lambda_k}$ is not dense in $L^1([0,1])$.
2. There exists $h\in L^\infty([0,1])$ such that $\{x:h(x)\ne0\}$ has positive measure and

    $$
    \int_0^1 x^{\lambda_k} h(x)\,dx=0\qquad(k\ge1).
    $$

The powers are taken on $0<x\le1$; the choice of values at zero is immaterial. The condition on $h$ means that its almost-everywhere class is nonzero, not that it must be nonzero almost everywhere.

## Depends on

- [Real power of a real number](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md): real powers, including integrable singularities at zero.
- [Span of a set of vectors](../../../LinearAlgebra/bases-and-dimension/span.md): the real linear span of the given family.
- [Closure of a subset](../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md): closure in the $L^1$ norm.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the spaces with exponents $1$ and $\infty$.
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): Lebesgue measure on the unit interval.
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): integration of each product over $[0,1]$.

## Proof depends on

- [Derivatives and integrals of power laws](../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md): integrability of each power for $\lambda_k>-1$.
- [Density criterion via the annihilator](../../banach-spaces/duality-and-weak-topologies/annihilators-and-the-bipolar-theorem/topological-annihilator-eq-bot-iff-dense.md): the Hahn–Banach criterion for a proper closed span.
- [The dual of $L^1$ is $L^\infty$ for a σ-finite measure](../../../MeasureTheory/lp-spaces/duality-of-lp-spaces/dual-of-l1/l1-dual-sigma-finite.md): representation of the separating functional by integration against a bounded class.

## Sources

- P. Borwein and T. Erdélyi, [*The full Müntz theorem in $C[0,1]$ and $L_1[0,1]$*](https://people.tamu.edu/~terdelyi/papers-online/Fullmuntz.pdf), Journal of the London Mathematical Society (2) 54 (1996), 102–110, author version, §4, p. 11, equivalence immediately after (4.4) in the proof of Theorem 2.3; §2, p. 3, for the exponent range.
