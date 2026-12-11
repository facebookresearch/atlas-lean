# Structural identifiability of the Bergman minimal model

From noise-free continuous observation of plasma glucose under a known non-trivial non-below-basal insulin excursion and off-basal initial glucose, all four parameters $(G_0, p_1, p_2, p_3)$—and therefore both $S_G$ and $S_I$—are uniquely determined.

**Theorem.** In the [Bergman minimal model](bergman-minimal-model-of-glucose-disappearance.md) with known basal constants $G_b > 0$ and $I_b \ge 0$, fix $T > 0$ and a continuous insulin input $I : [0, T] \to \mathbb{R}$ such that $u(t) = I(t) - I_b \ge 0$ on $[0, T]$ and $u \not\equiv 0$ on $[0, T]$. Suppose two parameter tuples $(G_0, p_1, p_2, p_3)$ and $(\tilde{G}_0, \tilde{p}_1, \tilde{p}_2, \tilde{p}_3)$ in $\mathbb{R}_{>0}^4$ with $G_0 \ne G_b$ produce identical glucose trajectories $G(t) = \tilde{G}(t)$ for all $t \in [0, T]$. Then $G_0 = \tilde{G}_0$, $p_1 = \tilde{p}_1$, $p_2 = \tilde{p}_2$, and $p_3 = \tilde{p}_3$.

**Proof sketch.** Evaluating at $t = 0$ yields $G_0 = G(0) = \tilde{G}_0 \ne G_b$. Extending $u$ by $0$ (or restricting the integrating-factor formula from the [positivity theorem](bergman-minimal-model-positivity-and-integrating-factor.md) to $[0, T]$) yields $G(t) > 0$ for all $t \in [0, T]$, so the glucose ODE gives $X(t) = -\dot{G}(t)/G(t) - p_1(1 - G_b/G(t))$ and identically for $\tilde{X}(t)$ with $\tilde{p}_1$. Subtracting at $t = 0$, where $X(0) = \tilde{X}(0) = 0$, gives $(p_1 - \tilde{p}_1)(1 - G_b/G_0) = 0$; since $G_0 \ne G_b$, this forces $p_1 = \tilde{p}_1$. Consequently $X(t) = \tilde{X}(t)$ for all $t \in [0, T]$, and subtracting the two $X$-ODEs yields

$$(p_2 - \tilde{p}_2)\,X(t) = (p_3 - \tilde{p}_3)\,u(t) \qquad \text{for all } t \in [0, T].$$

We verify that $X$ and $u$ are linearly independent on $[0, T]$. Suppose $a X(t) = b u(t)$ for all $t \in [0, T]$ with $(a, b) \ne (0, 0)$. Since $u \not\equiv 0$, we must have $a \ne 0$, so $X(t) = k u(t)$ with $k = b/a$. If $k = 0$, then $X \equiv 0$, so $\dot{X} = p_3 u \equiv 0$, contradicting $u \not\equiv 0$ and $p_3 > 0$. If $k \ne 0$, then $u = X/k$ is continuously differentiable on $[0, T]$ with $u(0) = X(0)/k = 0$ and satisfies the homogeneous linear ODE $k u'(t) = (p_3 - p_2 k) u(t)$, whose unique solution with $u(0) = 0$ is $u \equiv 0$, again a contradiction. Hence $p_2 = \tilde{p}_2$ and $p_3 = \tilde{p}_3$.

## Depends on

- [Bergman minimal model of glucose disappearance](bergman-minimal-model-of-glucose-disappearance.md)
- [Positivity and integrating-factor solution of the Bergman minimal model](bergman-minimal-model-positivity-and-integrating-factor.md)

## Proof depends on

- [Positivity and integrating-factor solution of the Bergman minimal model](bergman-minimal-model-positivity-and-integrating-factor.md)

## Sources

- S. Audoly, G. Bellu, L. D'Angiò, M. P. Saccomani, and C. Cobelli, "Global identifiability of nonlinear models of biological systems", *IEEE Transactions on Biomedical Engineering* 48(1) (2001), 55–65 (global structural identifiability of the Bergman minimal glucose–insulin model), <https://doi.org/10.1109/10.900248>.
- R. N. Bergman, Y. Z. Ider, C. R. Bowden, and C. Cobelli, "Quantitative estimation of insulin sensitivity", *American Journal of Physiology-Endocrinology and Metabolism* 236(6) (1979), E667–E677, <https://doi.org/10.1152/ajpendo.1979.236.6.E667>.
