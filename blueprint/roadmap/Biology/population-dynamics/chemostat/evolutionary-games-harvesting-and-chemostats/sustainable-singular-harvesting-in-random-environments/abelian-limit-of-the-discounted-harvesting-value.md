# Abelian limit of the discounted harvesting value

This page connects the discounted harvesting problem, which maximizes the expected present value of the cumulative harvest at rate $r$, to the undiscounted long-run average problem, through the behaviour of the rescaled value $rV_r$ as the discount rate tends to zero.

**Setting.** An unharvested population density follows

$$dX_t = X_t\mu(X_t)\,dt + \sigma(X_t)\,dB_t,$$

where $B$ is a standard one-dimensional Brownian motion, with continuous $\mu, \sigma$ on $(0,\infty)$, $\sigma > 0$ and the Engelbert–Schmidt local integrability condition, so that weak solutions exist and are unique; both boundaries $0$ and $\infty$ are unattainable (natural or entrance: no extinction, no explosion). Let $S'(x) = \exp\big(-\int_c^x 2\mu(y)y/\sigma^2(y)\,dy\big)$, with $c > 0$ an arbitrary constant, be the scale density and $m'(x) = 2/(\sigma^2(x)S'(x))$ the speed density; the speed measure gives $m((a,b)) = \int_a^b m'(y)\,dy$. A harvesting strategy (an admissible strategy) is a non-decreasing, right-continuous process $Z$ adapted to the filtration of $B$, with $Z_{0-} = 0$ (the cumulative harvest), giving

$$dX^Z_t = X^Z_t\mu(X^Z_t)\,dt + \sigma(X^Z_t)\,dB_t - dZ_t, \qquad X^Z_0 = x > 0,$$

and $\mathbb{E}_x$ denotes expectation for this initial density. Assume (A1) $\mu$ is non-increasing with $\mu(0+) > \eta$ and $\mu(\infty) < -\eta$ for some $\eta > 0$; (A2) $x\mu(x)$ has a unique maximizer $\hat x$, increasing before and decreasing after it; (A3) $m((x,y))$ stays finite as $x \downarrow 0$. Let $b^*$ be the unique zero of $f(x) = \int_0^x\big(\mu(y)y - \mu(x)x\big)m'(y)\,dy$, and let $\ell^* = \sup_Z\liminf_{T\to\infty}\frac1T\mathbb{E}_x\int_0^T dZ_s$ be the maximal long-run expected average yield.

Consider discount rates $r > 0$ for which $\theta_r(x) = (\mu(x) - r)x$ satisfies (B1) $\lim_{x\downarrow0}\theta_r(x) \ge 0$ and $\lim_{x\to\infty}\theta_r(x) < -\varepsilon$ for some $\varepsilon > 0$, and (B2) $\theta_r$ attains a unique maximum at $\hat x_r \in (0, x_{r0})$, $x_{r0} = \inf\{x > 0 : \theta_r(x) = 0\}$. Let $V_r(x) = \sup_Z \mathbb{E}_x\int_0^\infty e^{-rs}\,dZ_s$ be the maximal expected discounted yield at rate $r$.

**Theorem.** For these discount rates, $\lim_{r\to0+} rV_r(x) = \mu(b^*)b^* = \ell^*$ for all $x$.

## Sources

- Luis H.R. Alvarez E., Alexandru Hening, "Optimal sustainable harvesting of populations in random environments", Stochastic Processes and their Applications 150 (2022), 678–698, <https://doi.org/10.1016/j.spa.2019.02.008>. Published version of arXiv:1807.02464, cited next; locators there refer to the arXiv version.
- Luis H. R. Alvarez E., Alexandru Hening, "Optimal sustainable harvesting of populations in random environments", arXiv (2018). Section 3, Theorem 3.1. <https://doi.org/10.48550/arXiv.1807.02464>
