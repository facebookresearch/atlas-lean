# Bramson Logarithmic Delay of KPP Fronts

For the Fisher–KPP equation with steep initial data, the front lags behind its linear-speed position by exactly $(3/(2\sqrt2))\ln t$ plus a constant, and the solution converges to the minimal-speed traveling wave.

Consider

$$
u_t = \tfrac12 u_{xx} + u - u^2, \qquad x\in\mathbb{R},\ t>0, \qquad u(x,0) = u_0(x),
$$

with $u_0$ measurable and $0 \le u_0 \le 1$. The minimal traveling-wave speed is $\sqrt2$; let $w$ be the corresponding decreasing wave, $u(x,t) = w(x - \sqrt2\,t)$, with $w(-\infty)=1$, $w(+\infty)=0$ and $w(0)=1/2$. Assume

- (steepness) $\int_0^\infty y\, e^{\sqrt2\, y}\, u_0(y)\, dy < \infty$, and
- (non-degeneracy) there are $\eta>0$, $M>0$ and $N>0$ with $\int_x^{x+N} u_0(y)\,dy \ge \eta$ for all $x \le -M$.

Then there is a constant $C$, depending on $u_0$, such that with

$$
m(t) = \sqrt2\, t - \frac{3}{2\sqrt2}\ln t + C,
$$

one has

$$
\lim_{t\to\infty} \sup_{x\in\mathbb{R}} \left| u(x,t) - w(x - m(t)) \right| = 0 .
$$

In particular any choice of front position, such as the point where $u(\cdot,t) = 1/2$, satisfies $m(t) = \sqrt2\,t - (3/(2\sqrt2))\ln t + C + o(1)$; this covers Heaviside data $u_0 = \mathbf{1}_{(-\infty,0]}$. Initial data with heavier tails, for which the steepness condition fails, produce a smaller logarithmic correction or a faster front.

## Context

The logarithmic delay is the hallmark of pulled fronts, which are driven by the leading edge, and it governs the propagation of autocatalytic chemical fronts and invading populations. Its probabilistic counterpart is the position of the maximum of branching Brownian motion.

## Depends on

None.

## Proof depends on

None.

## Expansion

Via McKean's representation, $1 - u(x,t)$ for Heaviside-type data is the probability that the maximum of a binary branching Brownian motion at time $t$ lies below $x$, so the front position is the median of this maximum; general data are handled by a Feynman–Kac representation along the branching paths. Bramson compares the maximum with Brownian paths constrained to stay below a curved barrier, uses the Brownian bridge estimate that such paths survive with probability of order $t^{-3/2}$, and from this extracts the $-(3/(2\sqrt2))\ln t$ correction; a second-moment argument and a coupling of the front with the traveling wave then give convergence with a constant shift. Prerequisites are branching Brownian motion and its many-to-one and many-to-two formulas, Brownian bridge barrier estimates, the McKean–Feynman–Kac representation for the KPP equation, uniqueness and stability of the minimal wave modulo translation, and comparison principles for the parabolic equation.

## Sources

- [M. D. Bramson, Maximal displacement of branching Brownian motion, Comm. Pure Appl. Math. 31 (1978) 531–581](https://doi.org/10.1002/cpa.3160310502)
- [M. Bramson, Convergence of solutions of the Kolmogorov equation to travelling waves, Mem. Amer. Math. Soc. 44 (1983), no. 285](https://doi.org/10.1090/memo/0285)
