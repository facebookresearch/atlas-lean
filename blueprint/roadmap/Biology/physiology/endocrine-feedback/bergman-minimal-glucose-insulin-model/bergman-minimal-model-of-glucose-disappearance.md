# Bergman minimal model of glucose disappearance

The Bergman minimal model (Model VI of Bergman et al., 1979) couples plasma glucose clearance to an unobserved remote insulin-action compartment driven by plasma insulin during an intravenous glucose tolerance test, defining glucose effectiveness and the insulin sensitivity index.

**Definition.** Fix basal plasma glucose $G_b > 0$, basal plasma insulin $I_b \ge 0$, initial post-bolus glucose $G_0 > 0$, and positive rate parameters $p_1, p_2, p_3 > 0$. Let $I : [0, \infty) \to \mathbb{R}$ be a continuous measured plasma insulin profile. The **Bergman minimal model of glucose disappearance** is the two-variable nonautonomous ODE system for plasma glucose $G(t)$ and remote insulin action $X(t)$:

$$\frac{dG}{dt}(t) = -\bigl(p_1 + X(t)\bigr)\,G(t) + p_1 G_b, \qquad G(0) = G_0,$$

$$\frac{dX}{dt}(t) = -p_2\,X(t) + p_3\,\bigl(I(t) - I_b\bigr), \qquad X(0) = 0.$$

The two canonical physiological indices defined by the model are **glucose effectiveness** $S_G = p_1 > 0$ (fractional insulin-independent glucose uptake rate) and the **insulin sensitivity index**

$$S_I = \frac{p_3}{p_2} > 0.$$

## Depends on

None.

## Proof depends on

None.

## Sources

- R. N. Bergman, Y. Z. Ider, C. R. Bowden, and C. Cobelli, "Quantitative estimation of insulin sensitivity", *American Journal of Physiology-Endocrinology and Metabolism* 236(6) (1979), E667–E677, Model VI ($S_I = p_3 / p_2$), <https://doi.org/10.1152/ajpendo.1979.236.6.E667>.
- R. N. Bergman, L. S. Phillips, and C. Cobelli, "Physiologic evaluation of factors controlling glucose tolerance in man: measurement of insulin sensitivity and beta-cell glucose sensitivity from the response to intravenous glucose", *Journal of Clinical Investigation* 68(6) (1981), 1456–1467, <https://doi.org/10.1172/JCI110398>.
