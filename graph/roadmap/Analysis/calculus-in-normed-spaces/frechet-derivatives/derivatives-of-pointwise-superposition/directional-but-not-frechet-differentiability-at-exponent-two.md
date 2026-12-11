# Directional and Fréchet differentiability of superposition at exponent two

Let $\Omega\subseteq\mathbb R^n$, $n\ge1$, be bounded and Lebesgue measurable with positive measure. Suppose $\varphi:\mathbb R\to\mathbb R$ is continuously differentiable with bounded derivative. On real $L^2(\Omega)$, the superposition map is Gâteaux differentiable: at each $u$ there is a bounded linear map $h\mapsto(\varphi'\circ u)h$ and for each fixed $h$,

$$ \lim_{t\to0}\left\|\frac{N_\varphi(u+th)-N_\varphi(u)}{t}-(\varphi'\circ u)h\right\|_2=0. $$

In contrast, $N_\varphi:L^2(\Omega)\to L^2(\Omega)$ cannot be Fréchet differentiable on the whole space unless $\varphi$ is affine, that is, $\varphi(s)=c+ds$ for real constants $c,d$.

## Depends on

- [Pointwise superposition on real Lebesgue spaces](pointwise-superposition-on-real-lebesgue-spaces.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Continuous differentiability on a set](../../smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../derivative-at-a-point.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../operator-theory/bounded-operators/bounded-linear-operator.md)

## Proof depends on

- [Hölder's inequality with an essentially bounded factor](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/e-lp-norm-le-e-lp-norm-mul-e-lp-norm-top.md): boundedness of the scalar derivative makes multiplication by it bounded on $L^2$.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-theorem.md): each directional difference quotient is bounded in absolute value by $\|\varphi'\|_\infty |h|$.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): pointwise scalar differentiation and domination of the squared error by $4\|\varphi'\|_\infty^2|h|^2$ give convergence in $L^2$ for fixed $h$.
- [Sierpiński's theorem on atomless measures](../../../../MeasureTheory/measures/atomless-measures/is-atomless-exists-subset-measure-eq.md): positive, finite, atomless Lebesgue measure on $\Omega$ gives sets $E$ of arbitrarily small positive measure.
- [Integral of a constant on a set](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): at $u=0$, test the Fréchet remainder on $h=s\mathbf 1_E$ for fixed $s\ne0$. Its norm divided by $\|h\|_2$ is $|\varphi(s)-\varphi(0)-s\varphi'(0)|/|s|$, independent of $|E|$. Its vanishing in the limit forces affinity.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=15), §13.3, Example 13.13, the paragraph beginning with the limiting case after (13.19), printed p. 392; Definition 13.9 on p. 389 for the directional derivative.
