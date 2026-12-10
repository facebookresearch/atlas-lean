# Bimodality of an inducible operon under bursting

For an inducible operon whose effector is produced in random bursts, this page asks for the explicit stationary density of the effector level across cells, and for the parameter ranges in which this density has two modes.

**Model.** In a population of cells, let $x \ge 0$ be the (dimensionless) level of the slow effector of an inducible operon, degraded at rate $\gamma$ and produced in bursts at rate $\gamma\kappa_b f(x)$, where $\kappa_b$ is a dimensionless constant and $f(x) = \dfrac{1 + x^n}{K + x^n}$ with $K > 1$ and Hill coefficient $n$. Burst amplitudes are exponentially distributed with density $h(y) = b^{-1}e^{-y/b}$ (mean burst size $b$). The density $u(t,x)$ of $x$ across cells obeys

$$\partial_t u - \gamma\,\partial_x(xu) = -\gamma\kappa_b f(x)u + \gamma\kappa_b\int_0^x f(y)u(t,y)h(x-y)\,dy,$$

and its unique stationary density is $u_*(x) = \dfrac{\mathcal{C}}{x}\,e^{-x/b}\exp\Big[\kappa_b\int^x \dfrac{f(y)}{y}\,dy\Big]$, with $\mathcal{C}$ a normalizing constant (see the page Stationary density under bursting noise). Here $u_*(0)$ denotes the limit of $u_*(x)$ as $x \to 0$, and an interior maximum is a local maximum of $u_*$ at some $x > 0$. Deterministic bistability means that the noise-free operon model has two locally stable steady states.

**Theorem.** For the inducible operon this is

$$u_*(x) = \mathcal{C}\,e^{-x/b}\,x^{\kappa_b/K - 1}\,(K + x^n)^{\theta}, \qquad \theta = \frac{\kappa_b}{n}\Big(1 - \frac1K\Big),$$

whose interior critical points solve $\frac{1}{\kappa_b}\big(\frac{x}{b} + 1\big) = \frac{1 + x^n}{K + x^n}$. Let $x_\pm$ be the positive roots of the tangency equation $x^{2n} - (K-1)\big[n - \frac{K+1}{K-1}\big]x^n - nb(K-1)x^{n-1} + K = 0$ and $\kappa_{b\pm} = \frac{x_\mp + b}{b}\cdot\frac{K + x_\mp^n}{1 + x_\mp^n}$. Then $u_*$ is bimodal of type 1 ($u_*(0) = \infty$ and a single interior maximum) for $\kappa_{b-} < \kappa_b < K$, and bimodal of type 2 ($u_*(0) = 0$ and two interior maxima $0 < \tilde x_1 < \tilde x_3$) for $\kappa_{b-} < \kappa_b < \kappa_{b+}$ and $K < \kappa_b$ (for $n = 4$, $K = 10$, $b = 1$: $\kappa_{b-} \approx 4.29$, $\kappa_{b+} \approx 14.35$). This is the stochastic counterpart of deterministic bistability.

## Sources

- Michael C. Mackey, Marta Tyran-Kamińska and Romain Yvinec, "Molecular distributions in gene regulatory dynamics", *Journal of Theoretical Biology* 274 (2011), 84–96, <https://doi.org/10.1016/j.jtbi.2011.01.020>. Preprint version: arXiv:1009.5810 (2010), Section 4 (inducible-operon bimodality analysis: the explicit density, the critical-point equation, the tangency equation for $x_\pm$, the formula for $\kappa_{b\pm}$ and the unimodal and bimodal types), <https://doi.org/10.48550/arXiv.1009.5810>.
