# The natural state space of the core–periphery model

In [Krugman's core–periphery model](krugman-core-periphery-model.md), define the *natural parameters*

$$\phi = T^{1-\sigma} \in (0, 1), \qquad x = \frac{L_U/2}{L + L_U/2} = \frac{1 - \mu}{1 + \mu} \in (0, 1), \qquad \theta = \frac{\mu\sigma}{\sigma - 1} > 0,$$

(trade freeness (17), the "lumpy-feet" parameter (20), with the value given by the normalizations, and the forward-linkage parameter (21)). For $\lambda \in (0, 1)$ and the [instantaneous equilibrium](instantaneous-equilibrium-exists-uniquely.md) at $\lambda$, define the *natural variables*

$$\eta = \frac{\lambda w_1}{(1 - \lambda)w_2}, \qquad Y = \frac{Y_1}{Y_2}, \qquad \Delta = \frac{G_1^{1-\sigma}}{G_2^{1-\sigma}}, \qquad q = \Bigl(\frac{v_1}{v_2}\Bigr)^{\sigma}.$$

For given $\phi, x \in (0, 1)$ and $\theta \ge 0$, the *natural system* in the unknowns $Y > 0$, $\Delta \in (\phi, 1/\phi)$ and $q > 0$, at a given $\eta > 0$, is

$$Y = \frac{\eta + x}{1 + \eta x}, \qquad \eta\Delta^\theta = q\,\frac{\Delta - \phi}{1 - \Delta\phi}, \qquad q = \Delta^\theta\,\frac{Y + \Delta\phi}{Y\phi + \Delta}. \tag{26}$$

**Theorem.**

1. For every $\lambda \in (0, 1)$, the natural variables of the instantaneous equilibrium satisfy $\phi < \Delta < 1/\phi$ and the natural system (26) at $\eta$, and $(w_1/w_2)^\sigma = (Y + \phi\Delta)/(\phi Y + \Delta)$.
2. For any $\phi, x \in (0, 1)$, $\theta \ge 0$ and $\eta > 0$, the natural system has exactly one solution $(Y(\eta), \Delta(\eta), q(\eta))$. $Y(\cdot)$ is strictly increasing on $(0, \infty)$; $q$ is increasing in $Y$ at fixed $\Delta$; at points where $q = 1$, $\Delta$ is increasing in $\eta$; and $(Y(1), \Delta(1), q(1)) = (1, 1, 1)$.

**Proof.** (1) Write $\Delta_j = G_j^{1-\sigma}$. The first equation and the wage-ratio identity are shown in the reduction step of the [instantaneous-equilibrium page](instantaneous-equilibrium-exists-uniquely.md), using $\eta = \Lambda\omega$. By the price-index equations, $\Delta_1 - \phi\Delta_2 = (1 - \phi^2)\lambda w_1^{1-\sigma} > 0$ and $\Delta_2 - \phi\Delta_1 = (1 - \phi^2)(1 - \lambda)w_2^{1-\sigma} > 0$, so $\phi < \Delta < 1/\phi$ and

$$\frac{\Delta - \phi}{1 - \phi\Delta} = \frac{\lambda w_1^{1-\sigma}}{(1 - \lambda)w_2^{1-\sigma}} = \eta\,\Bigl(\frac{w_1}{w_2}\Bigr)^{-\sigma}.$$

Since $v_j = w_jG_j^{-\mu}$,

$$q = (w_1/w_2)^\sigma(\Delta_1/\Delta_2)^{\mu\sigma/(\sigma-1)} = (w_1/w_2)^\sigma\Delta^\theta.$$

Substituting the wage-ratio identity gives the third equation, and substituting $(w_1/w_2)^\sigma = q\Delta^{-\theta}$ in the display gives the second.

## Depends on

- [Krugman's core–periphery model](krugman-core-periphery-model.md)
- [Existence, uniqueness and continuity of the instantaneous equilibrium](instantaneous-equilibrium-exists-uniquely.md)

## Proof depends on

- [Existence, uniqueness and continuity of the instantaneous equilibrium](instantaneous-equilibrium-exists-uniquely.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- F. Robert-Nicoud, "The structure of simple ‘New Economic Geography’ models (or, On identical twins)", *Journal of Economic Geography* 5(2):201–234, 2005, <https://doi.org/10.1093/jnlecg/lbh037>: Section 2.6, Steps 2–4, pp. 211–215: (17)–(19) (the source writes $\eta$ for the mobile-expenditure ratio), (20) and the value $x = (1 - \mu)/(1 + \mu)$, (21) and the no-black-hole condition, (23)–(25), the system (26) ("The model in (26) is identical to the model in (11)"), the comparative statements $\partial Y/\partial\eta > 0$ and $\partial q/\partial Y > 0$, and fn. 20 ($\phi < \Delta < 1/\phi$; $\partial\Delta/\partial\eta > 0$ when $q = 1$). Part 1 writes out the substitution stated in the published text. Part 2 (uniqueness of the solution of (26) for each $\eta$, and monotonicity of $\Delta$ without fixing $q = 1$) is derived here; it sharpens fn. 20. Read in the published version.
