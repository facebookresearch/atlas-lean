# Cauchy index of a rational function on an interval

Let $R$ be a [real closed field](../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/squares-and-powers-in-real-closed-fields/real-closed-field.md) with a total order compatible with its field operations, and let $F\in R(X)$ be a rational function.

Let $F\ne0$ and $x\in R$. Write $F=(X-x)^mu$ with $m\in\mathbb Z$ and a quotient $u$ of two polynomials that are both nonzero at $x$. The integer $m$, the order of $F$ at $x$, and the value $u(x)$ are determined by $F$ and $x$. Let $e=\operatorname{sign}(u(x))\in\{1,-1\}$. The point $x$ is a *pole* of $F$ if $m<0$.

- The *sign* $\sigma(F,x)$ is $e$ if $m=0$ and $0$ if $m\ne0$.
- The *half-indices* are $I_x^+(F)=\frac e2$ and $I_x^-(F)=\frac{(-1)^me}2$ if $x$ is a pole, and $I_x^+(F)=I_x^-(F)=0$ otherwise.

For $F=0$ the sign and both half-indices are $0$ at every point. For $a<b$ in $R$ the *Cauchy index* of $F$ on the interval from $a$ to $b$ is

$$
\operatorname{Ind}_a^b(F)=I_a^+(F)+\sum_{a<x<b}\bigl(I_x^+(F)-I_x^-(F)\bigr)-I_b^-(F).
$$

The sum is finite, since $F$ has finitely many poles. The endpoints may be poles.

## Depends on

- [Real closed field](../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/squares-and-powers-in-real-closed-fields/real-closed-field.md)
- [An ordered field](../../../SetTheory/number-systems/order-completeness-of-the-real-line/ordered-field.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here over $R$
- [A polynomial over an integral domain has at most as many roots as its degree](../card-roots-le-degree.md), for the finite number of poles

## Proof depends on

- The multiplicity of a point as a root, for the existence and uniqueness of $m$ and $u(x)$: dividing a nonzero polynomial by $X-x$ as long as its value at $x$ is $0$ ends, because the degree drops, and the last quotient is not $0$ at $x$ (`Polynomial.rootMultiplicity` and `Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero` in Mathlib)

## Related topics

- For $R=\mathbb R$ the library has a Cauchy index on the whole line, `RealPolynomialIndex.cauchyIndex p q` in the module `MathlibExt.Algebra.Polynomial.RealCauchyIndex`: the sum of $I_x^+(q/p)-I_x^-(q/p)$ over all real poles $x$ of $q/p$. It is another index than $\operatorname{Ind}_a^b$: it has no endpoints and no half-terms. The two agree if all real poles of $q/p$ lie strictly between $a$ and $b$.

## Expansion

Compare the definitions with Definitions 1, 2 and 5 of the article cited below.

## Sources

- Daniel Perrucci and Marie-Françoise Roy, [*A new general formula for the Cauchy index on an interval with subresultants*](https://doi.org/10.1016/j.jsc.2020.07.016), *Journal of Symbolic Computation* **109** (2022), 465–481; in [arXiv:1812.02470v2](https://arxiv.org/pdf/1812.02470v2), Definitions 1 and 2, pp. 2–3, and Definition 5, p. 4.
