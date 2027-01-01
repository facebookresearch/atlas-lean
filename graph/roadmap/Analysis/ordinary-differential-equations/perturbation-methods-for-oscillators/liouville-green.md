# Liouville–Green error bounds

Let $I=(a,b)$ be a nonempty real interval, allowing either endpoint to be infinite. Let $f:I\to(0,\infty)$ be $C^2$ and $g:I\to\mathbb R$ continuous. Fix $c\in I$ and put

$$
p(x)=f(x)^{-1/4},\qquad S(x)=\int_c^x\sqrt{f(t)}\,dt,\qquad
h(x)=\left|p(x)p''(x)-\frac{g(x)}{\sqrt{f(x)}}\right|.
$$

Suppose $\int_a^b h(t)\,dt<\infty$, with endpoint integrals understood as improper limits. Write $V_+(x)=\int_a^x h(t)\,dt$ and $V_-(x)=\int_x^b h(t)\,dt$.

For each choice of sign there are real $C^2$ functions $w_\pm,\eta_\pm$ on $I$ such that $w_\pm''=(f+g)w_\pm$ and

$$
w_\pm(x)=p(x)e^{\pm S(x)}(1+\eta_\pm(x)),
\qquad
\max\!\left\{|\eta_\pm(x)|,\frac{|\eta_\pm'(x)|}{2\sqrt{f(x)}}\right\}
\le e^{V_\pm(x)/2}-1\quad(x\in I).
$$

Their endpoint asymptotics are

$$
w_+(x)\sim p(x)e^{S(x)}\quad(x\to a^+),\qquad
w_-(x)\sim p(x)e^{-S(x)}\quad(x\to b^-),
$$

where each ratio tends to one. No linear independence is asserted.

## Depends on

- [Scalar linear differential equations](../linear-systems-and-fundamental-matrices/duhamel-s-formula/scalar-linear-ordinary-differential-equation.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Continuous maps](../../../Topology/topological-spaces/continuous-map.md)
- [Real powers](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Real square root](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Exponential power series](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Integrability on a set](../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-on-a-set/using-the-restricted-measure.md)
- [Asymptotic equivalence](../../asymptotic-analysis/asymptotic-equivalence/relative-error-of-smaller-order.md)

## Proof depends on

- [Forcing kernel for a scalar linear equation](../linear-systems-and-fundamental-matrices/duhamel-s-formula/last-normalized-solution-as-the-forcing-kernel.md)
- [Generalized Grönwall inequality](../existence-and-uniqueness-of-solutions/picard-iteration/generalized-gronwall-inequality.md)
- [Derivative of an integral at its upper endpoint](../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Integral of a derivative](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Bolzano–Weierstrass theorem](../../sequences-and-series/limits-of-real-sequences/bolzano-weierstrass.md)
- [First variation and the open domain of the solution map](../dependence-on-initial-data/first-variation-of-a-nonautonomous-banach-ode.md)

## Sources

- F. W. J. Olver and R. Wong, [*Asymptotic Approximations*, §2.7(iii)](https://dlmf.nist.gov/2.7.iii), *NIST Digital Library of Mathematical Functions*, version 1.2.9 (December 15, 2026), Liouville–Green approximation theorem, (2.7.20)–(2.7.27), under the finite total variation hypothesis of (2.7.26)–(2.7.27).
