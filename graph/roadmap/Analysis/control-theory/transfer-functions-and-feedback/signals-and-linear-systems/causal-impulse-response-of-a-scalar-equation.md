# Causal impulse response of a scalar differential equation

Let $L=a_n D^n+\cdots+a_1D+a_0$ be a scalar constant-coefficient differential operator, with $n\ge1$ and $a_n\ne0$. A causal impulse response of $L$ is a locally integrable function $h:\mathbb R\to\mathbb R$ with $h(t)=0$ for $t<0$ that solves $Lh=\delta_0$ in the distributional sense:

$$\sum_{k=0}^{n}(-1)^k a_k\int_{\mathbb R}h(t)\,\varphi^{(k)}(t)\,dt=\varphi(0)$$

for every smooth compactly supported test function $\varphi$ on $\mathbb R$. The zero initial data are taken before the impulse, not as a requirement that the right derivatives vanish after it.

## Depends on

- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): here the time domain for testing is the whole real line, including zero.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md): $\varphi^{(k)}$ is the $k$-th derivative.

## Related topics

- [The full derivative of a distribution](../../../distributions/distributional-derivatives/exists-fderiv-distribution.md): the derivatives in $Lh$ are distributional, so a jump can contribute at $t=0$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §6.4.2, pp. 314–315 (the delta function as a generalized function, used only under an integral), and §6.4.3, pp. 315–316 (the impulse response as the solution of $Lx=\delta(t)$, the initial-data convention in Remark 6.4.2, and constant-coefficient equations). Lebl gives no test-function definition; the distributional formulation above is this page's.
