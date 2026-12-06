# First Ray–Knight theorem for Brownian local time at a hitting time

For standard Brownian motion started at $0$ and stopped at the first hitting time $T_a = \inf\{t \ge 0 : B_t = a\}$ ($a > 0$), the spatial local-time profile $(L_{T_a}^{a - x})_{0 \le x \le a}$ is a squared Bessel process of dimension $2$ started at $0$.

Let $(B_t)_{t \ge 0}$ be a standard real Brownian motion with $B_0 = 0$, fix $a > 0$, and let $T_a = \inf\{t \ge 0 : B_t = a\}$ (which is almost surely finite). Let $(L_t^y)_{t \ge 0, y \in \mathbb{R}}$ be the jointly continuous Tanaka local time of $B$. Then the process $(L_{T_a}^{a - x})_{0 \le x \le a}$ is a **squared Bessel process of dimension $2$** ($\mathrm{BESQ}^2$) starting from $0$, that is, it has the law of $\|W_x\|^2 = (W_x^1)^2 + (W_x^2)^2$ ($0 \le x \le a$) for a two-dimensional standard Brownian motion $W = (W^1, W^2)$ starting at $0$, solving

$$
dZ_x = 2\sqrt{Z_x}\, d\beta_x + 2\, dx, \qquad Z_0 = 0.
$$

Furthermore, conditionally on $L_{T_a}^0$, the process $(L_{T_a}^{-x})_{x \ge 0}$ is a squared Bessel process of dimension $0$ ($\mathrm{BESQ}^0$) started at $L_{T_a}^0$ and independent of $(L_{T_a}^{a - x})_{0 \le x \le a}$.

## Depends on

- [Existence of Brownian motion](../../construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Yamada–Watanabe pathwise uniqueness for Hölder-type diffusion coefficients](../../stochastic-differential-equations/yamada-watanabe-pathwise-uniqueness-holder-1-2-d.md)
- [Trotter's theorem on joint continuity of Brownian local time](trotter-jointly-continuous-brownian-local-time.md)

## Proof depends on

- [Strong Markov property of Brownian motion](../../strong-markov-property-and-reflection-principle/strong-markov.md)
- [Yamada–Watanabe pathwise uniqueness for Hölder-type diffusion coefficients](../../stochastic-differential-equations/yamada-watanabe-pathwise-uniqueness-holder-1-2-d.md)
- [Trotter's theorem on joint continuity of Brownian local time](trotter-jointly-continuous-brownian-local-time.md)
- [Occupation-times density formula for Brownian motion](occupation-times-density-formula.md)
- [Meyer–Tanaka formula for convex functions of Brownian motion](tanaka-meyer-formula-for-convex-functions.md)

## Sources

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-06400-9), Chapter XI, Section 2, Theorem 2.2 (p. 455).
- D. Ray, *Sojourn times of diffusion processes*, Illinois J. Math. 7 (1963), 615–630, [Project Euclid](https://doi.org/10.1215/ijm/1255645099).
