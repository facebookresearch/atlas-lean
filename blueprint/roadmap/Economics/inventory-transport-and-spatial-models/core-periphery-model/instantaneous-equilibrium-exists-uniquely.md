# Existence, uniqueness and continuity of the instantaneous equilibrium

In [Krugman's core–periphery model](krugman-core-periphery-model.md), write $\phi = T^{1-\sigma} \in (0, 1)$ and $x = (1 - \mu)/(1 + \mu) \in (0, 1)$.

**Theorem.**

1. For every $\lambda \in [0, 1]$ the instantaneous equilibrium system has exactly one solution $(Y_1, Y_2, G_1, G_2, w_1, w_2)$ with $G_1, G_2, w_1, w_2 > 0$.
2. Each of these six variables is a continuous function of $\lambda$ on $[0, 1]$.
3. In this solution, for $\lambda \in [0, 1)$, the wage ratio $\omega = w_1/w_2$ is the unique zero in $(0, \infty)$ of

    $$H(\omega; \Lambda) = \sigma\ln\omega - \ln R\bigl(Y(\Lambda\omega), \Delta(\Lambda\omega^{1-\sigma})\bigr), \qquad \Lambda = \frac{\lambda}{1 - \lambda},$$

    where $R(Y, \Delta) = (Y + \phi\Delta)/(\phi Y + \Delta)$, $Y(u) = (u + x)/(1 + xu)$ and $\Delta(z) = (z + \phi)/(\phi z + 1)$.

**Proof.** Write $\Delta_j = G_j^{1-\sigma} > 0$. By [constant mobile expenditure](constant-mobile-expenditure.md), every solution has $\lambda w_1 + (1 - \lambda)w_2 = 1$ (C).

*The reduced equation.* Let $\lambda \in (0, 1)$, take a solution and put $\omega = w_1/w_2$. By (C), $\lambda w_1 = \Lambda\omega/(1 + \Lambda\omega)$ and $(1 - \lambda)w_2 = 1/(1 + \Lambda\omega)$, so the income equations give

$$Y_1/Y_2 = \frac{\mu\Lambda\omega + (1 - \mu)(1 + \Lambda\omega)/2}{\mu + (1 - \mu)(1 + \Lambda\omega)/2} = Y(\Lambda\omega),$$

after dividing numerator and denominator by $(1 + \mu)/2$. Dividing the two price-index equations by $(1 - \lambda)w_2^{1-\sigma}$ gives $\Delta_1/\Delta_2 = \Delta(\Lambda\omega^{1-\sigma})$. Dividing the two wage equations, and multiplying numerator and denominator by $\Delta_1/Y_2$, gives $\omega^\sigma = R(Y_1/Y_2, \Delta_1/\Delta_2)$. So $H(\omega; \Lambda) = 0$.

*$H$ has exactly one zero.* For $Y, \Delta > 0$, $R \in (\phi, 1/\phi)$, so $|\ln R| < \ln(1/\phi)$; hence $H \to -\infty$ as $\omega \to 0^+$ and $H \to +\infty$ as $\omega \to \infty$. Put $e = Y\Delta(1 - \phi^2)/\bigl((Y + \phi\Delta)(\phi Y + \Delta)\bigr)$. Expanding the denominator shows $e \in (0, 1)$, and $\partial\ln R/\partial\ln Y = e$, $\partial\ln R/\partial\ln\Delta = -e$. Similarly

$$\alpha = d\ln Y/d\ln u = u(1 - x^2)/\bigl((u + x)(1 + xu)\bigr) \in [0, 1)$$

and

$$\beta = d\ln\Delta/d\ln z = z(1 - \phi^2)/\bigl((z + \phi)(\phi z + 1)\bigr) \in [0, 1).$$

With $u = \Lambda\omega$ and $z = \Lambda\omega^{1-\sigma}$,

$$\frac{\partial H}{\partial\ln\omega} = \sigma - e\alpha - e\beta(\sigma - 1) \ge \sigma(1 - e) > 0,$$

and the same bound holds for $\Lambda = 0$, where $Y \equiv x$ and $\Delta \equiv \phi$. So for each $\Lambda \ge 0$, $H(\cdot; \Lambda)$ is strictly increasing (mean value theorem) and has exactly one zero $\omega(\Lambda)$ (intermediate value theorem). $H$ is jointly continuous on $(0, \infty) \times [0, \infty)$. Given $\varepsilon > 0$ and $\Lambda^*$,

$$H(\omega(\Lambda^*) - \varepsilon; \Lambda^*) < 0 < H(\omega(\Lambda^*) + \varepsilon; \Lambda^*),$$

so the same strict signs hold for $\Lambda$ near $\Lambda^*$, and then $|\omega(\Lambda) - \omega(\Lambda^*)| < \varepsilon$. Hence $\omega(\cdot)$ is continuous on $[0, \infty)$.

*$\lambda \in (0, 1)$: existence and uniqueness.* By the reduction and (C), any solution has $\omega = \omega(\Lambda)$, $w_2 = 1/(\lambda\omega + 1 - \lambda)$ and $w_1 = \omega w_2$, and then $Y_j$ and $G_j$ are fixed by the income and price-index equations; so there is at most one solution. Conversely, define $w_1, w_2, Y_j, G_j$ in this way. The income and price-index equations hold by construction. Put $A = Y_1/\Delta_1 + \phi Y_2/\Delta_2$ and $B = \phi Y_1/\Delta_1 + Y_2/\Delta_2$. As in the reduction, $A/B = R(Y_1/Y_2, \Delta_1/\Delta_2) = \omega^\sigma$, so $A = cw_1^\sigma$ and $B = cw_2^\sigma$ for some $c > 0$. By the price-index and income equations,

$$\lambda w_1^{1-\sigma}A + (1 - \lambda)w_2^{1-\sigma}B = Y_1 + Y_2 = \mu(\lambda w_1 + (1 - \lambda)w_2) + 1 - \mu = 1,$$

so $c(\lambda w_1 + (1 - \lambda)w_2) = c = 1$. Thus the wage equations hold.

*$\lambda = 0$.* By (C), $w_2 = 1$. Then $Y_1 = (1 - \mu)/2$, $Y_2 = (1 + \mu)/2$, $\Delta_1 = \phi$ and $\Delta_2 = 1$; the first wage equation fixes $w_1^\sigma = Y_1/\phi + \phi Y_2 > 0$, and the second holds because $\phi Y_1/\phi + Y_2 = 1 = w_2^\sigma$. So there is exactly one solution, and $w_1/w_2 = \omega(0)$, because $H(\cdot; 0) = 0$ reads $\omega^\sigma = (x + \phi^2)/(\phi(1 + x)) = Y_1/\phi + \phi Y_2$ (use $1/(1 + x) = (1 + \mu)/2$). *$\lambda = 1$*: exchanging the labels of the regions maps solutions at $\lambda$ to solutions at $1 - \lambda$.

*Continuity.* On $[0, 1)$, $\lambda \mapsto \Lambda$ and $\omega(\cdot)$ are continuous, hence so are $w_2 = 1/(\lambda\omega + 1 - \lambda)$, $w_1 = \omega w_2$, and the $Y_j$ and $G_j$ given by the income and price-index equations. On $(0, 1]$ use the relabeling.

## Depends on

- [Krugman's core–periphery model](krugman-core-periphery-model.md)

## Proof depends on

- [Constant mobile expenditure in the core–periphery model](constant-mobile-expenditure.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- F. Robert-Nicoud, "The structure of simple ‘New Economic Geography’ models (or, On identical twins)", *Journal of Economic Geography* 5(2):201–234, 2005, <https://doi.org/10.1093/jnlecg/lbh037>: Section 2.4, system (11), p. 210; Section 2.5, p. 210 ("the system in (11) can be viewed as providing an implicit solution for $v_1 - v_2$ as a function of $\lambda$", with the real wages written $v_j$ here); Appendix 1, proof of Lemma 2(a), p. 231, the ratio form (51) and the assertion that its endogenous variables are continuous functions of $\Lambda$. **Derived prerequisite:** existence and uniqueness of the instantaneous equilibrium, and the monotonicity argument for the reduced equation, are this page's; the published text states continuity in Appendix 1. Read in the published version.
