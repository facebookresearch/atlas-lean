# Real solutions from a nonreal indicial root

Let $P(x)y''+Q(x)y'+R(x)y=0$ have real polynomial coefficients and a regular singular point at zero. Suppose the indicial roots are a pair of nonreal conjugates. Choose one root $r$. On a sufficiently small interval $0<x<\varepsilon$, the Frobenius method gives a complex solution

$$z(x)=x^r\sum_{k=0}^{\infty}a_k x^k,\qquad a_0\ne0.$$

The two functions $x\mapsto\operatorname{Re}z(x)$ and $x\mapsto\operatorname{Im}z(x)$ are linearly independent over $\mathbb R$ and solve the original real equation on that interval.

## Depends on

- [Frobenius solutions on the positive side of a singular point](positive-side-frobenius-solution.md): the exponent and the coefficients may be complex while $x$ is positive and real.
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md): the family here consists of two real solution functions.

## Proof depends on

- [Fuchs’s fundamental pair at a regular singular point](../../../complex-analysis/differential-equations-in-the-complex-domain/fuchs-fundamental-pair.md): for two indicial roots whose difference is not an integer, for each root $r$ a solution $\zeta^rh(\zeta)$ of the complex equation with $h(0)=1$.
- [Coefficient identity for a scalar Frobenius solution](../../../complex-analysis/differential-equations-in-the-complex-domain/frobenius-coefficient-identity.md): the recurrence that computes the coefficients $a_k$ from $a_0$.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): on the positive axis the derivative in $x$ is the complex derivative.
- [The derivative after applying an involution](../../../calculus-in-normed-spaces/frechet-derivatives/differentiation-and-involution/the-derivative-after-applying-an-involution.md): the involution here is complex conjugation.
- [The sum of a power series is analytic on its ball of convergence](../sum-analytic-on-ball-of-convergence.md): in particular the series tends to $a_0$ at zero.
- [Addition law for the complex exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md): for the modulus and the phase of $x^r$ with $x>0$.
- [Equality of complex exponential values](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/equality-of-complex-exponential-values.md): for the period of the phase.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §7.3.2, Theorem 7.3.1 and equation (7.3), p. 345, and item (vi), p. 347, for the real solution pair; §7.3.1, pp. 342–343, for the positive-side series convention.
