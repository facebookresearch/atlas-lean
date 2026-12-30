# Uniform Airy approximation across a simple turning point

Olver and Wong give the following estimate in the Liouville coordinate $\xi$, with the simple zero of the leading coefficient at $0$. Let $I=(a,b)$ with $-\infty\le a<0<b\le+\infty$ and $\psi:I\to\mathbb R$ smooth. Assume that the function

$$
H(\xi)=\frac12\int_{\min(0,\xi)}^{\max(0,\xi)}
\frac{\psi(v)}{\sqrt{|v|}}\,dv,\qquad H(0)=0,
$$

has finite total variation on $I$. The integral at zero is improper.

Use the real Airy functions $\operatorname{Ai},\operatorname{Bi}$, solutions of $Y''(s)=sY(s)$ with the following data, where $\Gamma$ is Euler's gamma function:

$$
\begin{aligned}
\operatorname{Ai}(0)&=\frac{3^{-2/3}}{\Gamma(2/3)}, &
\operatorname{Ai}'(0)&=-\frac{3^{-1/3}}{\Gamma(1/3)},\\
\operatorname{Bi}(0)&=\frac{3^{-1/6}}{\Gamma(2/3)}, &
\operatorname{Bi}'(0)&=\frac{3^{1/6}}{\Gamma(1/3)}.
\end{aligned}
$$

Let $c$ be the real crossing $\operatorname{Ai}(c)=\operatorname{Bi}(c)$ nearest zero. For $Y$ equal to either function use the envelope

$$
M_Y(s)=\begin{cases}
\sqrt{\operatorname{Ai}(s)^2+\operatorname{Bi}(s)^2},&s\le c,\\
\sqrt{2}\,Y(s),&s>c.
\end{cases}
$$

For each choice of $Y$ and all sufficiently large real $u>0$ there is a smooth solution $W_Y$ on $I$ of

$$
W_Y''(\xi)=(u^2\xi+\psi(\xi))W_Y(\xi)
$$

such that, with $C$ independent of $u$ and $\xi$,

$$
\left|W_Y(\xi)-Y(u^{2/3}\xi)\right|
\le \frac{C}{u}M_Y(u^{2/3}\xi)\qquad(\xi\in I).
$$

## Depends on

- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the control function $H$, with the integrable singularity at zero.
- [Airy’s ordinary differential equation](../../special-functions/airy-equation-at-zero/airy-equation.md)
- [Bounded variation on a set](../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Real-axis estimates for the Airy functions](airy-real-axis-estimates.md): bound the envelope product at both ends of the line.
- [Wronskian](../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md): normalisation of the comparison kernel.
- [Intermediate value theorem](../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): locate the crossing before either solution can vanish when moving left from zero.
- [Mean value theorem](../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): monotonicity of the ratio of the envelopes.
- [Uniform limit theorem](../../../Topology/uniform-spaces/uniform-limit-theorem.md): pass from truncated integrals to continuous functions on $I$.
- [Maximum on a compact set](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): bound the envelope product between the two tails.
- [Variation of a smooth curve](../../real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/e-variation-on-icc-eq-of-real-integral-n.md): apply to $H$ on closed intervals avoiding zero.
- [Monotone convergence](../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): exhaust each half of $I$ in the absolute integral.
- [Completeness for bounded continuous maps](../../../Topology/function-spaces/completeness-of-bounded-continuous-maps.md): use the supremum metric after division by the envelope.
- [Banach fixed-point theorem](../../fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md): solve the weighted Volterra equation on all of $I$ for large $u$.
- [Linear ODE existence and uniqueness](../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): the Airy comparison solutions.
- [Variation of constants for a variable matrix](../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md): the Airy comparison kernel on compact subintervals.

## Remarks

The source's claims beyond the statement above. For an equation $w''=(u^2 f+g)w$ with a simple zero of $f$ at $z_0$ and analytic $g$ there, Olver and Wong use $\xi(z_0)=0$, $(dz/d\xi)^2 f(z)=\xi$ and $W=(dz/d\xi)^{-1/2}w$ (DLMF §2.8(i), (2.8.1)–(2.8.6), Case II). In a separate two-turning-point problem, Yafaev's preprint (not used to settle the estimate above) gives a Bohr–Sommerfeld rule for eigenvalues $\lambda$ of $-h^2d^2/dx^2+V(x)$ on the real line near a fixed energy satisfying Assumptions 2.1–2.2: for turning points $x_-<x_+$ bounding the well and some integer $n$, the integral of $\sqrt{\lambda-V(x)}$ between them is $\pi h(n+1/2)+O(h^2)$ as $h\downarrow0$ (§4.1, (4.4)–(4.5), Theorem 4.1, pp. 10–11).

## Sources

- F. W. J. Olver and R. Wong, [*NIST Digital Library of Mathematical Functions*, §2.8(iii)](https://dlmf.nist.gov/2.8#iii), version 1.2.9 (15 December 2026), (2.8.14)–(2.8.23), including the variation hypothesis after (2.8.18). At $n=1$ both variation tests concern $H=|\xi|^{1/2}B_0$ and the derivative sums are empty.
- F. W. J. Olver, [*NIST Digital Library of Mathematical Functions*, §9.2](https://dlmf.nist.gov/9.2), version 1.2.9 (15 December 2026), (9.2.1)–(9.2.7), Airy normalisation and Wronskian; [§9.9(i)](https://dlmf.nist.gov/9.9#i), location of the real zeros.
- D. R. Yafaev, [*The semiclassical limit of eigenfunctions of the Schrödinger equation and the Bohr-Sommerfeld quantization condition, revisited*](https://arxiv.org/abs/1009.1378v1), arXiv:1009.1378v1 (7 September 2010), Assumptions 2.1–2.2, pp. 2–3, and §4.1, pp. 10–11, for the remark only.
