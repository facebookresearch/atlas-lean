# Bramson's logarithmic shift theorem for the Fisher–KPP equation

This node covers M. Bramson's theorem (1978, 1983) determining the exact second-order front position and convergence to the minimal-speed traveling wave for the one-dimensional Fisher–KPP equation $\partial_t u = \frac{1}{2}\partial_{xx} u + u(1 - u)$ (or $\partial_t u = \partial_{xx} u + u(1 - u)$ with minimal speed $c^* = 2$). For Heaviside initial data $u(0, x) = 1_{x \le 0}$ (and more generally any initial datum $0 \le u_0 \le 1$ bounded away from $0$ near $-\infty$ and satisfying Bramson's condition $\int_0^\infty x\,e^{x}\,u_0(x)\,dx < \infty$ under $\partial_{xx}$, or $\int_0^\infty x\,e^{\sqrt{2} x}\,u_0(x)\,dx < \infty$ under $\frac{1}{2}\partial_{xx}$), Bramson proved using the McKean branching-Brownian-motion representation that there exists a constant $C = C(u_0) \in \mathbb{R}$ such that the median front position $m(t) = \sup\{x : u(t, x) \ge 1/2\}$ satisfies

$$
m(t) = 2 t - \frac{3}{2}\,\ln t + C + o(1) \qquad (t \to \infty)
$$

(under $\partial_t u = \partial_{xx} u + u(1-u)$), and $u(t, x + m(t)) \to w_2(x)$ uniformly in $x \in \mathbb{R}$, where $w_2$ is the minimal-speed traveling front ($w_2'' + 2 w_2' + w_2(1 - w_2) = 0$, $w_2(-\infty) = 1$, $w_2(+\infty) = 0$), unique up to translation and normalized by $w_2(0) = 1/2$ since $m(t)$ is the median. For such data, Bramson showed that the integrability condition is necessary and sufficient for $m(t) - \bigl(2t - \frac{3}{2}\ln t\bigr)$ to converge.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. McKean's representation of the Fisher–KPP solution $1 - u(t, x) = \mathbb{E}\bigl[\prod_{k=1}^{N(t)} (1 - u_0(x - X_k(t)))\bigr]$ via binary branching Brownian motion (BBM).
2. Ballot-theorem / spinal-decomposition estimates for the maximum $M_t = \max_k X_k(t)$ of BBM, deriving the $-\frac{3}{2}\ln t$ (or $-\frac{3}{2\sqrt{2}}\ln t$ under $\frac{1}{2}\partial_{xx}$) logarithmic delay.
3. Proof of uniform convergence $u(t, x + m(t)) \to w_2(x)$ along the shifted frame $m(t) = 2t - \frac{3}{2}\ln t + C + o(1)$.

## Sources

- M. Bramson, "Maximal displacement of branching Brownian motion", *Communications on Pure and Applied Mathematics* 31 (1978), 531–581.
- M. Bramson, *Convergence of Solutions of the Kolmogorov Equation to Travelling Waves*, Memoirs of the American Mathematical Society, Vol. 44, No. 285, AMS, Providence, 1983.
