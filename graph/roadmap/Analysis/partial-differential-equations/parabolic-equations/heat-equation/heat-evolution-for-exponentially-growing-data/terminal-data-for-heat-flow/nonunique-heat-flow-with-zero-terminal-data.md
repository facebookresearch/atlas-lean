# Nonunique heat flow with zero terminal data

For negative times $t$, put $f(t)=\exp(-1/t^2)$. Write $f^{(j)}$ for its $j$th ordinary derivative on $(-\infty,0)$, with $f^{(0)}=f$. For $x\in\mathbb R$ define

$$
U(x,t)=\sum_{j=0}^{\infty}\frac{x^{2j}}{(2j)!}\,f^{(j)}(t)\quad (t<0),
\qquad U(x,0)=0.
$$

This is a nonzero solution of $U_t=U_{xx}$ on $\mathbb R\times(-\infty,0)$ with $\lim_{t\uparrow0}U(x,t)=0$ for each $x$. Thus prescribing the terminal temperature to be zero does not determine a unique solution when no growth bound is imposed.

## Depends on

- [Power series of the exponential function](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Classical time derivative](../../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Partial derivative along a coordinate axis](../../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Fréchet derivative at a point](../../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Convergence of a series in order](../../../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md)

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Cauchy estimates along a complex line](../../../../../complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/norm-iterated-fderiv-apply-diag-le.md)
- [Interchange of limits and derivatives at interior points](../../../../../real-functions/differential-calculus/interchange-of-limits-and-derivatives/has-deriv-at-of-tendsto-uniformly-on-icc.md)
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): for fixed $x$, a summable majorant uniform in $t$ just below zero makes the series tails uniformly small. Each finite partial sum tends to zero by flatness of the seed, so the full sum has zero terminal trace.
- [Reindexing the derivative series for terminal heat flow](reindexing-the-derivative-series-for-terminal-heat-flow.md)

## Expansion


The reindexing lemma identifies the formal time and second spatial derivative series. Supply bounds giving locally uniform convergence of the defining series and its first time and first two spatial derivative series at negative times. For each fixed $x$, also supply a summable majorant near $t=0$ so that the vanishing limits of the individual terms imply a zero terminal trace.

## Related topics

- [Tychonoff's nonuniqueness example for the heat equation, with its growth](../../heat-equation-on-euclidean-space/tychonoffs-example-with-a-growth-bound.md)

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§5.5, Example 5.19, p. 161](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=164) (series, termwise initial limit and reindexing for positive time); [continuation on p. 162](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=165) (the same definition at negative times and nonuniqueness with zero terminal data).
