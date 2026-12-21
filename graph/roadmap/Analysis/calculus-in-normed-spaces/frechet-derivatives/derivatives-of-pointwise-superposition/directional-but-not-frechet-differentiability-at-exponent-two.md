# Directional and Fréchet differentiability of superposition at exponent two

Let $\Omega\subseteq\mathbb R^n$, $n\ge1$, be bounded and Lebesgue measurable with positive measure. Suppose $\varphi:\mathbb R\to\mathbb R$ is continuously differentiable with bounded derivative. On real $L^2(\Omega)$, the superposition map is Gâteaux differentiable: at each $u$ there is a bounded linear map $h\mapsto(\varphi'\circ u)h$ and for each fixed $h$,

$$ \lim_{t\to0}\left\|\frac{N_\varphi(u+th)-N_\varphi(u)}{t}-(\varphi'\circ u)h\right\|_2=0. $$

In contrast, $N_\varphi:L^2(\Omega)\to L^2(\Omega)$ cannot be Fréchet differentiable on the whole space unless $\varphi$ is affine, that is, $\varphi(s)=c+ds$ for real constants $c,d$.

## Depends on

- [Pointwise superposition on real Lebesgue spaces](pointwise-superposition-on-real-lebesgue-spaces.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Continuous differentiability on a set](../../smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../derivative-at-a-point.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Hölder's inequality with an essentially bounded factor](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/e-lp-norm-le-e-lp-norm-mul-e-lp-norm-top.md): boundedness of the scalar derivative makes multiplication by it bounded on $L^2$.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Sierpiński's theorem on atomless measures](../../../../MeasureTheory/measures/atomless-measures/is-atomless-exists-subset-measure-eq.md)
- [Integral of a constant on a set](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, §13.3, Example 13.13, final paragraph on p. 392](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=15), states the limiting Gâteaux result and the affine exception to Fréchet differentiability; [Definition 13.9, p. 389](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=12) specifies the directional limit. The example omits the measure-theoretic proofs; it does not give an indicator-function remainder calculation.
