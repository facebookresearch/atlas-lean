# Self-enhanced nonlinear morphogen degradation and amplitude robustness

Replacing linear morphogen decay with self-enhanced power-law degradation $D c''(x) = k c(x)^n$ ($n > 1$) yields an exact decaying power-law steady state $c(x) = A(x + x_0)^{-2/(n-1)}$ whose French-flag threshold position remains bounded as source flux $j_0 \to \infty$, eliminating the unbounded logarithmic drift of linear gradients.

**Setting.** Consider the steady-state synthesis–diffusion–nonlinear-degradation boundary-value problem on $[0, \infty)$ with diffusivity $D > 0$, degradation coefficient $k > 0$, cooperativity exponent $n > 1$, and boundary source flux $j_0 > 0$:

$$D\, c''(x) = k\, c(x)^n \quad (x > 0), \qquad -D\, c'(0) = j_0, \qquad \lim_{x \to \infty} c(x) = 0, \qquad c(x) > 0.$$

Define the exponent $p = \frac{2}{n - 1} > 0$ and the constants

$$A = \left(\frac{p(p + 1)\, D}{k}\right)^{1/(n-1)} > 0, \qquad x_0(j_0) = \left(\frac{p D A}{j_0}\right)^{1/(p+1)} > 0.$$

**Theorem (Power-law profile and flux-perturbation robustness).**

1. **Exact steady-state solution:** The function $c(x) = A (x + x_0(j_0))^{-p}$ is a strictly positive, strictly decreasing $C^\infty$ solution of the boundary-value problem on $[0, \infty)$.
2. **Bounded threshold shift:** Fix any threshold $\theta \in (0, c(0))$ so the threshold position $x_\theta(j_0) = (A/\theta)^{1/p} - x_0(j_0) > 0$ is well defined. For any increase of source flux from $j_0$ to $j_0' > j_0$, the boundary shift satisfies

$$0 < x_\theta(j_0') - x_\theta(j_0) = x_0(j_0) - x_0(j_0') < x_0(j_0),$$

and $\lim_{j_0' \to \infty} x_\theta(j_0') = (A / \theta)^{1/p} < \infty$. By contrast, in the linear degradation model ($n = 1$), scaling flux by $j_0' / j_0$ shifts the threshold by $\lambda \ln(j_0' / j_0) \to \infty$.

## Depends on

- [French-flag boundary position for a threshold](../threshold-position.md)
- [Doubling the source flux shifts boundaries by $\lambda \log 2$](../threshold-position-two-mul.md)

## Proof depends on

- [French-flag boundary position for a threshold](../threshold-position.md)
- [Doubling the source flux shifts boundaries by $\lambda \log 2$](../threshold-position-two-mul.md)

## Sources

- A. Eldar, D. Rosin, B.-Z. Shilo, and N. Barkai, "Self-Enhanced Ligand Degradation Underlies Robustness of Morphogen Gradients", *Developmental Cell* 5(4) (2003), 635–646, Sec. "Theoretical Analysis" and Experimental Procedures. <https://doi.org/10.1016/S1534-5807(03)00292-2>
