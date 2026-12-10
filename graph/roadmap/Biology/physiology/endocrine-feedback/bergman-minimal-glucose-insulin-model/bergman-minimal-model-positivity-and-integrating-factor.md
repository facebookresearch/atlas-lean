# Positivity and integrating-factor solution of the Bergman minimal model

For every continuous plasma insulin input remaining at or above baseline and every positive initial glucose, the Bergman minimal model has a unique global solution on $[0, \infty)$ given explicitly by variation of constants, with nonnegative insulin action and strictly positive glucose for all time.

**Theorem.** Consider the [Bergman minimal model](bergman-minimal-model-of-glucose-disappearance.md) with $p_1, p_2, p_3, G_b, G_0 > 0$, $I_b \ge 0$, and continuous $I : [0, \infty) \to \mathbb{R}$ satisfying $I(t) \ge I_b$ for all $t \ge 0$.

**1. (Unique global solution.)** There exists a unique continuously differentiable global solution $(G, X)$ on $[0, \infty)$, given explicitly by

$$X(t) = p_3 \int_0^t e^{-p_2(t - s)}\,\bigl(I(s) - I_b\bigr)\,ds,$$

$$G(t) = e^{-\Lambda(t)}\Bigl(G_0 + p_1 G_b \int_0^t e^{\Lambda(s)}\,ds\Bigr), \qquad \Lambda(t) = p_1 t + \int_0^t X(u)\,du.$$

**2. (Strict positivity and upper envelope.)** For all $t \ge 0$, $X(t) \ge 0$ and

$$0 < G(t) \le G_b + (G_0 - G_b)_+\,e^{-p_1 t} \le \max(G_0, G_b).$$

**Proof sketch.** The $X$-equation is a nonautonomous linear scalar ODE driven by the continuous nonnegative forcing $p_3(I(t) - I_b)$, so [Duhamel's formula](../../../../Analysis/ordinary-differential-equations/duhamel-variation-of-constants.md) gives the unique global solution $X(t) \ge 0$. Substituting the continuous function $X(t)$ into the $G$-equation gives the linear time-varying scalar ODE $\dot{G} + (p_1 + X(t))G = p_1 G_b$, whose integrating factor $e^{\Lambda(t)}$ solves uniquely to the displayed expression. Since $G_0 > 0$ and $p_1 G_b e^{\Lambda(s)} > 0$, we have $G(t) > 0$ for all $t \ge 0$. Because $X(t) \ge 0$ and $G(t) > 0$, $\dot{G} \le -p_1(G - G_b)$, and integrating $e^{p_1 t}(G - G_b)$ yields $G(t) \le G_b + (G_0 - G_b)e^{-p_1 t}$, hence the displayed upper envelope.

## Depends on

- [Bergman minimal model of glucose disappearance](bergman-minimal-model-of-glucose-disappearance.md)

## Proof depends on

- [Bergman minimal model of glucose disappearance](bergman-minimal-model-of-glucose-disappearance.md)
- [Duhamel's formula (variation of constants)](../../../../Analysis/ordinary-differential-equations/duhamel-variation-of-constants.md)

## Sources

- A. De Gaetano and O. Arino, "Mathematical modelling of the intravenous glucose tolerance test", *Journal of Mathematical Biology* 40(2) (2000), 136–168, Section 2 (well-posedness and positivity of the Bergman glucose disappearance submodel), <https://doi.org/10.1007/s002850050007>.
- R. N. Bergman, Y. Z. Ider, C. R. Bowden, and C. Cobelli, "Quantitative estimation of insulin sensitivity", *American Journal of Physiology-Endocrinology and Metabolism* 236(6) (1979), E667–E677, <https://doi.org/10.1152/ajpendo.1979.236.6.E667>.
