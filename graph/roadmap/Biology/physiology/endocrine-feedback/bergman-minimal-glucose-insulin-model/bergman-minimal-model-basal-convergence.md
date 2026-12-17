# Basal convergence and integrated insulin sensitivity of the Bergman model

Whenever a non-below-basal insulin excursion decays back to baseline, both remote insulin action and plasma glucose converge globally to their basal values, and the total time-integrated insulin action equals the insulin sensitivity index times the integrated insulin excursion.

**Theorem.** Let $(G, X)$ be the global solution of the [Bergman minimal model](bergman-minimal-model-of-glucose-disappearance.md) with $p_1, p_2, p_3, G_b, G_0 > 0$, $I_b \ge 0$, and continuous input $u(t) = I(t) - I_b \ge 0$ on $[0, \infty)$.

**1. (Global basal convergence.)** If $\lim_{t \to \infty} u(t) = 0$, then $\lim_{t \to \infty} X(t) = 0$ and $\lim_{t \to \infty} G(t) = G_b$.

**2. (Operational identity for $S_I$.)** If $u \in L^1([0, \infty))$, then $X \in L^1([0, \infty))$ and

$$\int_0^\infty X(t)\,dt = \frac{p_3}{p_2} \int_0^\infty u(t)\,dt = S_I \int_0^\infty \bigl(I(t) - I_b\bigr)\,dt.$$

**Proof sketch.** For any $\varepsilon > 0$, choose $T$ with $u(s) \le \varepsilon$ for $s \ge T$; splitting the Duhamel integral in the [integrating-factor solution](bergman-minimal-model-positivity-and-integrating-factor.md) at $T$ gives $0 \le X(t) \le e^{-p_2(t-T)} X(T) + (p_3/p_2)\varepsilon$, so $X(t) \to 0$. Putting $w(t) = G(t) - G_b$ yields $\dot{w} + p_1 w = -X(t) G(t)$; since $G(t)$ is bounded by $\max(G_0, G_b)$ and $X(t) \to 0$, the forcing $-X(t) G(t) \to 0$, so the same Duhamel split gives $w(t) \to 0$, proving (1). For (2), applying Tonelli's theorem to the nonnegative kernel $p_3 e^{-p_2(t-s)} u(s)$ on $0 \le s \le t < \infty$ yields

$$\int_0^\infty X(t)\,dt = p_3 \int_0^\infty u(s) \Bigl(\int_s^\infty e^{-p_2(t-s)}\,dt\Bigr)\,ds = \frac{p_3}{p_2} \int_0^\infty u(s)\,ds.$$

## Depends on

- [Bergman minimal model of glucose disappearance](bergman-minimal-model-of-glucose-disappearance.md)
- [Positivity and integrating-factor solution of the Bergman minimal model](bergman-minimal-model-positivity-and-integrating-factor.md)

## Proof depends on

- [Positivity and integrating-factor solution of the Bergman minimal model](bergman-minimal-model-positivity-and-integrating-factor.md)

## Sources

- R. N. Bergman, Y. Z. Ider, C. R. Bowden, and C. Cobelli, "Quantitative estimation of insulin sensitivity", *American Journal of Physiology-Endocrinology and Metabolism* 236(6) (1979), E667–E677, <https://doi.org/10.1152/ajpendo.1979.236.6.E667>.
- A. De Gaetano and O. Arino, "Mathematical modelling of the intravenous glucose tolerance test", *Journal of Mathematical Biology* 40(2) (2000), 136–168, Section 2, <https://doi.org/10.1007/s002850050007>.
