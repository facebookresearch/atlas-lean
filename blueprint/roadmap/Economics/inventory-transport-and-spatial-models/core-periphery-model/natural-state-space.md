# The natural state space of the core–periphery model

In [Krugman's core–periphery model](krugman-core-periphery-model.md), define the *natural parameters*

$$\phi = T^{1-\sigma} \in (0, 1), \qquad x = \frac{L_U/2}{L + L_U/2} = \frac{1 - \mu}{1 + \mu} \in (0, 1), \qquad \theta = \frac{\mu\sigma}{\sigma - 1} > 0,$$

(trade freeness (17), the "lumpy-feet" parameter (20), with the value given by the normalizations, and the forward-linkage parameter (21)). For $\lambda \in (0, 1)$ and the [instantaneous equilibrium](instantaneous-equilibrium-exists-uniquely.md) at $\lambda$, define the *natural variables*

$$\eta = \frac{\lambda w_1}{(1 - \lambda)w_2}, \qquad Y = \frac{Y_1}{Y_2}, \qquad \Delta = \frac{G_1^{1-\sigma}}{G_2^{1-\sigma}}, \qquad q = \Bigl(\frac{v_1}{v_2}\Bigr)^{\sigma}.$$

For given $\phi, x \in (0, 1)$ and $\theta \ge 0$, the *natural system* in the unknowns $Y > 0$, $\Delta \in (\phi, 1/\phi)$ and $q > 0$, at a given $\eta > 0$, is

$$Y = \frac{\eta + x}{1 + \eta x}, \qquad \eta\Delta^\theta = q\,\frac{\Delta - \phi}{1 - \Delta\phi}, \qquad q = \Delta^\theta\,\frac{Y + \Delta\phi}{Y\phi + \Delta}. \tag{26}$$

**Theorem.**

1. For every $\lambda \in (0, 1)$, the natural variables of the instantaneous equilibrium satisfy $\phi < \Delta < 1/\phi$ and the natural system (26) at $\eta$, and $(w_1/w_2)^\sigma = (Y + \phi\Delta)/(\phi Y + \Delta)$.
2. For any $\phi, x \in (0, 1)$, $\theta \ge 0$ and $\eta > 0$, the natural system has exactly one solution $(Y(\eta), \Delta(\eta), q(\eta))$. The functions $Y(\cdot)$ and $\Delta(\cdot)$ are continuous and strictly increasing on $(0, \infty)$, $\Delta(\eta) \to \phi$ as $\eta \to 0^+$, $\Delta(\eta) \to 1/\phi$ as $\eta \to \infty$, and $(Y(1), \Delta(1), q(1)) = (1, 1, 1)$.

**Proof.** (1) Write $\Delta_j = G_j^{1-\sigma}$. The first equation and the wage-ratio identity are shown in the reduction step of the [instantaneous-equilibrium page](instantaneous-equilibrium-exists-uniquely.md), using $\eta = \Lambda\omega$. By the price-index equations, $\Delta_1 - \phi\Delta_2 = (1 - \phi^2)\lambda w_1^{1-\sigma} > 0$ and $\Delta_2 - \phi\Delta_1 = (1 - \phi^2)(1 - \lambda)w_2^{1-\sigma} > 0$, so $\phi < \Delta < 1/\phi$ and

$$\frac{\Delta - \phi}{1 - \phi\Delta} = \frac{\lambda w_1^{1-\sigma}}{(1 - \lambda)w_2^{1-\sigma}} = \eta\,\Bigl(\frac{w_1}{w_2}\Bigr)^{-\sigma}.$$

Since $v_j = w_jG_j^{-\mu}$, $q = (w_1/w_2)^\sigma(\Delta_1/\Delta_2)^{\mu\sigma/(\sigma-1)} = (w_1/w_2)^\sigma\Delta^\theta$. Substituting the wage-ratio identity gives the third equation, and substituting $(w_1/w_2)^\sigma = q\Delta^{-\theta}$ in the display gives the second.

(2) $Y$ is determined by $\eta$, and is strictly increasing and continuous because $dY/d\eta = (1 - x^2)/(1 + \eta x)^2 > 0$. Eliminating $q$, the second and third equations are equivalent to $\eta = P(\Delta; Y) := R(Y, \Delta)\,(\Delta - \phi)/(1 - \phi\Delta)$ together with $q = \Delta^\theta R(Y, \Delta)$, where $R(Y, \Delta) = (Y + \phi\Delta)/(\phi Y + \Delta) \in (\phi, 1/\phi)$. For fixed $Y$, $\ln P$ is strictly increasing in $\ln\Delta$ on $(\phi, 1/\phi)$. Its derivative is $\Delta/(\Delta - \phi) + \phi\Delta/(1 - \phi\Delta) + \partial\ln R/\partial\ln\Delta$; the first two terms sum to more than $1$, and $\partial\ln R/\partial\ln\Delta \in (-1, 0)$ (as computed on the instantaneous-equilibrium page). Also $P \to 0$ as $\Delta \to \phi^+$ and $P \to \infty$ as $\Delta \to (1/\phi)^-$. By the intermediate value theorem there is exactly one $\Delta(\eta)$, and $q(\eta)$ follows.

*Monotonicity.* Let $\eta' > \eta$ and $Y' = Y(\eta') > Y = Y(\eta)$. The elasticity of $Y$ in $\eta$ is $\eta(1 - x^2)/\bigl((\eta + x)(1 + \eta x)\bigr) \in (0, 1)$, and $\partial\ln R/\partial\ln Y \in (0, 1)$. By the mean value theorem, $\ln R(Y', \Delta) - \ln R(Y, \Delta) < \ln Y' - \ln Y < \ln\eta' - \ln\eta$. So $\ln P(\Delta(\eta); Y') - \ln\eta' < \ln P(\Delta(\eta); Y) - \ln\eta = 0$, and since $\ln P(\cdot; Y') - \ln\eta'$ is increasing with zero at $\Delta(\eta')$, $\Delta(\eta') > \Delta(\eta)$.

*Continuity and limits.* Continuity follows from joint continuity of $\ln P(\Delta; Y(\eta)) - \ln\eta$ and strict monotonicity in $\Delta$, by the sign-change argument of the instantaneous-equilibrium page. Since $R \in (\phi, 1/\phi)$, $(\Delta - \phi)/(1 - \phi\Delta) = \eta/R$ lies in $(\phi\eta, \eta/\phi)$, which tends to $0$ or $\infty$ with $\eta$. At $\eta = 1$: $Y = 1$, and $\Delta = 1$ solves $P(\Delta; 1) = 1$, so $q = 1$.

## Depends on

- [Krugman's core–periphery model](krugman-core-periphery-model.md)
- [Existence, uniqueness and continuity of the instantaneous equilibrium](instantaneous-equilibrium-exists-uniquely.md)

## Proof depends on

- [Existence, uniqueness and continuity of the instantaneous equilibrium](instantaneous-equilibrium-exists-uniquely.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- F. Robert-Nicoud, "The structure of simple ‘New Economic Geography’ models (or, On identical twins)", *Journal of Economic Geography* 5(2):201–234, 2005, <https://doi.org/10.1093/jnlecg/lbh037>: Section 2.6, Steps 2–4, pp. 211–215: (17)–(19) (the source writes $\eta$ for the mobile-expenditure ratio), (20) and the value $x = (1 - \mu)/(1 + \mu)$, (21) and the no-black-hole condition, (23)–(25), the system (26) ("The model in (26) is identical to the model in (11)"), the comparative statements $\partial Y/\partial\eta > 0$ and $\partial q/\partial Y > 0$, and fn. 20 ($\phi < \Delta < 1/\phi$; $\partial\Delta/\partial\eta > 0$ when $q = 1$). Part 1 writes out the substitution stated in the published text. Part 2 (uniqueness of the solution of (26) for each $\eta$, and monotonicity of $\Delta$ without fixing $q = 1$) is derived here; it sharpens fn. 20. Read in the published version.
