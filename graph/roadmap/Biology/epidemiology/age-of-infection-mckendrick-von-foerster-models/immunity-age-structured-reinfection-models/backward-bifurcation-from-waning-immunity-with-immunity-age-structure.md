# Backward bifurcation from waning immunity with immunity-age structure

Susceptibles $S$, latents $E$, asymptomatic $A$ and symptomatic $I$ infectives, and immune individuals with density $r(\tau)$ over **immunity age** $\tau \ge 0$ (time since vaccination or recovery) form the model of Jing, Xue and Yang, with [parameters](../params-2.md): recruitment $\Lambda$, vaccination rate $\alpha$, natural and disease death rates $u$ and $\mu$, rate $\sigma$ at which latents become infectious, recovery rates $\gamma_A$ and $\gamma_I$, symptomatic fraction $\rho$, relative infectiousness $\theta$ and $\epsilon$ of latents and asymptomatics, transmission rate $\beta_s$ to susceptibles, and a reinfection profile $\beta_{r0}$: immune individuals of immunity age $\tau$ are reinfected at rate $\bar\beta\,\beta_{r0}(\tau)\,\lambda$, where $\bar\beta$ is the reinfection scale. Assume the source's hypotheses: $\Lambda, \alpha, u, \mu, \sigma, \gamma_A, \gamma_I, \beta_s > 0$, $\theta, \epsilon \in (0, 1]$, $0 < \rho \le 1$, and $\beta_{r0}$ takes values in $(0, 1]$ on $[0, \infty)$ and is nondecreasing there.

For a state $x = (S, E, A, I, r)$ let $N = S + E + A + I + \int_0^\infty r\,d\tau$ and $\lambda = (\theta E + \epsilon A + I)/N$, with $\lambda = 0$ when $N = 0$. An [equilibrium](../is-equilibrium-3.md) at reinfection scale $\bar\beta$ is a state, with no sign condition, such that $r$ and $\beta_{r0} r$ are integrable on $(0, \infty)$ and

$$\Lambda - \beta_s S\lambda - (\alpha + u)S = 0, \qquad \Big(\beta_s S + \int_0^\infty \bar\beta\,\beta_{r0}(\tau)\,r(\tau)\,d\tau\Big)\lambda - (\sigma + u)E = 0,$$

$$(1-\rho)\sigma E - (\gamma_A + u)A = 0, \qquad \rho\sigma E - (\gamma_I + \mu + u)I = 0,$$

$$r(\tau) = \alpha S + \gamma_A A + \gamma_I I - \int_0^\tau \big(\bar\beta\,\beta_{r0}(h)\,\lambda + u\big)\,r(h)\,dh \quad \text{for every } \tau \ge 0,$$

the last equation being the stationary immunity-age equation $\partial_\tau r = -(\bar\beta\,\beta_{r0}\lambda + u)\,r$ with boundary value $r(0) = \alpha S + \gamma_A A + \gamma_I I$, in integral form. The [disease-free equilibrium](../disease-free-equilibrium.md) is $P_0 = (S^0, 0, 0, 0, r^0)$ with $S^0 = \Lambda/(\alpha+u)$ and $r^0(\tau) = \tfrac{\alpha\Lambda}{\alpha+u}e^{-u\tau}$. States are compared by the [distance](../l1-dist.md) of $\mathbb R^4 \times L^1(0, \infty)$,

$$d(x, x') = |S - S'| + |E - E'| + |A - A'| + |I - I'| + \int_0^\infty |r(\tau) - r'(\tau)|\,d\tau,$$

which is $\infty$ when $r - r'$ is not integrable on $(0, \infty)$.

Write $K = \theta + \frac{(1-\rho)\sigma\epsilon}{\gamma_A + u} + \frac{\rho\sigma}{\gamma_I + \mu + u}$ and $J = \int_0^\infty \beta_{r0}(\tau)e^{-u\tau}\,d\tau$. The [basic reproduction number](../reproduction-number.md) at reinfection scale $\bar\beta$ is

$$\mathcal R_0 = \frac{K}{(\sigma+u)N^0}\Big(\beta_s S^0 + \int_0^\infty \bar\beta\,\beta_{r0}(\tau)\,r^0(\tau)\,d\tau\Big), \qquad N^0 = S^0 + \int_0^\infty r^0\,d\tau,$$

and the [critical reinfection scale](../critical-beta.md), the value of $\bar\beta$ at which $\mathcal R_0 = 1$, is

$$\bar\beta^* = \frac{1}{\alpha J}\Big(\frac{(\sigma+u)(\alpha+u)}{uK} - \beta_s\Big).$$

The [bifurcation coefficient](../bifurcation-coefficient.md) is

$$a = \frac{2u}{\Lambda}K\Big[\bar\beta^* J\Big(\frac{\alpha(\sigma+u)}{\alpha+u} + \frac{\gamma_A(1-\rho)\sigma}{\gamma_A + u} + \frac{\gamma_I\rho\sigma}{\gamma_I + \mu + u}\Big) - \frac{u}{\alpha+u}\big(\beta_s + \alpha\bar\beta^* J\big)\Big(1 + \frac{(1-\rho)\sigma}{u} + \frac{(\gamma_I + u)\rho\sigma}{u(\gamma_I + \mu + u)}\Big) - \frac{\alpha u}{\alpha+u}(\bar\beta^*)^2 K\int_0^\infty \beta_{r0}(\tau)e^{-u\tau}\!\int_0^\tau \beta_{r0}(h)\,dh\,d\tau\Big].$$

(The source's eq. (3) prints the third term in the second bracket as $\frac{(\gamma_I + u)\rho\sigma}{\gamma_I + \mu + u}$, a rate added to dimensionless terms; the kernel vector gives $\hat x_4(1 + \gamma_I/u) = \frac{(\gamma_I + u)\rho\sigma}{u(\gamma_I + \mu + u)}$, as written here.)

The disease-free equilibrium undergoes a [transcritical bifurcation](../has-transcritical-bifurcation.md) at $\bar\beta^*$ with slope $m \ne 0$ if there are $\delta > 0$, a function $b$ with $b(0) = \bar\beta^*$ and derivative $b'(0) = m$, and states $\varphi(s)$ such that:

- for $0 < |s| < \delta$, $\varphi(s)$ is an equilibrium at reinfection scale $b(s)$ with latent level $E = s$, and it is nonnegative ($S, E, A, I \ge 0$ and $r \ge 0$ on $[0, \infty)$) when $s > 0$;
- $d(\varphi(s), P_0) \to 0$ as $s \to 0$, $s \ne 0$;
- every equilibrium $x$ with $E \ne 0$ and $d(x, P_0) < \delta$, at a reinfection scale $\bar\beta$ with $|\bar\beta - \bar\beta^*| < \delta$, has $\bar\beta = b(E)$: near $(\bar\beta^*, P_0)$ the equilibria with $E \ne 0$ form this one branch, parametrized by $E$.

**Theorem.** Suppose $\bar\beta^* > 0$, that is, $\mathcal R_0 < 1$ at $\bar\beta = 0$. If $a > 0$, the disease-free equilibrium undergoes a transcritical bifurcation at $\bar\beta^*$ with some negative slope (a **backward** bifurcation). If $a < 0$, it undergoes one with some positive slope (a **forward** bifurcation).

## Sources

- Shuanglin Jing, Ling Xue, Jichen Yang, "Backward bifurcation arising from decline of immunity against emerging infectious diseases", arXiv (2024). Model (COVID_BB_EQ1) with boundary condition, disease-free equilibrium and $\mathcal R_0$, coefficient $a$ (EQ_DI4), Theorem 1.1 and its proof in §2. <https://doi.org/10.48550/arXiv.2406.01957>. Published version: Applied Mathematics Letters 158 (2024), article 109241, <https://doi.org/10.1016/j.aml.2024.109241>; locators above refer to the arXiv version.
