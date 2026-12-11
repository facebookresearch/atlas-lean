# Superposition derivative into the conjugate exponent

Let $\Omega\subseteq\mathbb R^n$ be bounded and Lebesgue measurable, $2<p<\infty$, and $q=p/(p-1)$. Assume $\varphi:\mathbb R\to\mathbb R$ is continuously differentiable and satisfies

$$ |\varphi'(s)|\le a+b|s|^{p-2}\quad(s\in\mathbb R),\qquad a,b>0. $$

On real Lebesgue spaces the superposition map $N_\varphi:L^p(\Omega)\to L^q(\Omega)$ is Fréchet differentiable. At $u\in L^p(\Omega)$ its derivative is the bounded linear multiplication operator

$$ (DN_\varphi(u)h)(x)=\varphi'(u(x))h(x) \quad\text{almost everywhere}. $$

## Depends on

- [Pointwise superposition on real Lebesgue spaces](pointwise-superposition-on-real-lebesgue-spaces.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Continuous differentiability on a set](../../smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../derivative-at-a-point.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../operator-theory/bounded-operators/bounded-linear-operator.md)

## Proof depends on

- [Norm continuity under a superposition growth bound](norm-continuity-under-a-superposition-growth-bound.md): with $r=p/(p-2)$, the derivative growth bound makes $u\mapsto\varphi'\circ u$ continuous from $L^p$ to $L^r$.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): since $1/q=1/r+1/p$, applying Hölder to the $q$th powers gives $\|vh\|_q\le\|v\|_r\|h\|_p$.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): along each scalar segment the remainder is $h\int_0^1[\varphi'(u+th)-\varphi'(u)]\,dt$. The derivative growth bound also gives growth of order at most $p-1$ for $\varphi$.
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md): the scalar integral bound on $[0,1]$ and integration in $x$ bound the remainder norm by $\|h\|_p\sup_{0\le t\le1}\|\varphi'(u+th)-\varphi'(u)\|_r$. The supremum tends to zero because $\|th\|_p\le\|h\|_p$.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=15), §13.3, Example 13.13, pointwise differentiation formula, (13.19), and the ensuing Fréchet derivative formula, printed p. 392.

## Related topics

- [The reaction term inherits the Hölder remainder of the kinetics](../../../partial-differential-equations/nonlinear-turing-instability/norm-nemytskii-sub-le.md): this estimate uses continuous fields with the supremum norm, not Lebesgue norms.
