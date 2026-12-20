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
- [Bounded linear operator between normed spaces, and its operator norm](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Norm continuity under a superposition growth bound](norm-continuity-under-a-superposition-growth-bound.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, §13.3, Example 13.13, (13.19), p. 392](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=15), states the Fréchet derivative as multiplication into the conjugate-exponent space. The measure-theoretic proof, including a norm estimate for the remainder, is not given there.

## Related topics

- [The reaction term inherits the Hölder remainder of the kinetics](../../../partial-differential-equations/nonlinear-turing-instability/norm-nemytskii-sub-le.md): this estimate uses continuous fields with the supremum norm, not Lebesgue norms.
