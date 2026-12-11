# Nonunique heat flow with zero terminal data

For negative times $t$, put $f(t)=\exp(-1/t^2)$. Write $f^{(j)}$ for its $j$th ordinary derivative on $(-\infty,0)$, with $f^{(0)}=f$. For $x\in\mathbb R$ define

$$
U(x,t)=\sum_{j=0}^{\infty}\frac{x^{2j}}{(2j)!}\,f^{(j)}(t)\quad (t<0),
\qquad U(x,0)=0.
$$

This is a nonzero solution of $U_t=U_{xx}$ on $\mathbb R\times(-\infty,0)$ with $\lim_{t\uparrow0}U(x,t)=0$ for each $x$. Thus prescribing the terminal temperature to be zero does not determine a unique solution when no growth bound is imposed.

## Depends on

- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Partial derivative along a coordinate axis](../../../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Convergence of a series in order](../../../../sequences-and-series/convergence/riemann-rearrangement-theorem/ordered-has-sum.md)

## Proof depends on

- [Interchange of limits and derivatives at interior points](../../../../real-functions/differential-calculus/interchange-of-limits-and-derivatives/has-deriv-at-of-tendsto-uniformly-on-icc.md)

## Expansion

Attach bounds for the derivative series on compact sets of negative times and for the series near zero that justify differentiation and passage to the terminal trace in Example 5.19 (Kinnunen, §5.5, pp. 161–162).

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§5.5, Example 5.19, p. 161](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=164) (series, termwise initial limit and reindexing for positive time); [continuation on p. 162](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=165) (the same definition at negative times and nonuniqueness with zero terminal data).
