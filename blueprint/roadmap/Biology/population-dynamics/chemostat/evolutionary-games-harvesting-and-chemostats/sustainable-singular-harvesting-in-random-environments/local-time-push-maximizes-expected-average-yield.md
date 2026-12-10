# Local-time push maximizes expected average yield

This page identifies the harvesting strategy that maximizes the long-run expected average harvest of a population whose density follows a one-dimensional diffusion, and the value of that maximal yield.

**Setting.** An unharvested population density follows

$$dX_t = X_t\mu(X_t)\,dt + \sigma(X_t)\,dB_t,$$

where $B$ is a standard one-dimensional Brownian motion, with continuous $\mu, \sigma$ on $(0,\infty)$, $\sigma > 0$ and the Engelbert–Schmidt local integrability condition, so that weak solutions exist and are unique; both boundaries $0$ and $\infty$ are unattainable (natural or entrance: no extinction, no explosion). Let $S'(x) = \exp\big(-\int_c^x 2\mu(y)y/\sigma^2(y)\,dy\big)$, with $c > 0$ an arbitrary constant, be the scale density and $m'(x) = 2/(\sigma^2(x)S'(x))$ the speed density; the speed measure gives $m((a,b)) = \int_a^b m'(y)\,dy$. A harvesting strategy (an admissible strategy) is a non-decreasing, right-continuous process $Z$ adapted to the filtration of $B$, with $Z_{0-} = 0$ (the cumulative harvest), giving

$$dX^Z_t = X^Z_t\mu(X^Z_t)\,dt + \sigma(X^Z_t)\,dB_t - dZ_t, \qquad X^Z_0 = x > 0,$$

and $\mathbb{E}_x$ denotes expectation for this initial density. Assume (A1) $\mu$ is non-increasing with $\mu(0+) > \eta$ and $\mu(\infty) < -\eta$ for some $\eta > 0$; (A2) $x\mu(x)$ has a unique maximizer $\hat x$, increasing before and decreasing after it; (A3) $m((x,y))$ stays finite as $x \downarrow 0$.

The long-run expected average yield of a strategy $Z$ is $\liminf_{T\to\infty}\frac1T\mathbb{E}_x\int_0^T dZ_s$, and a strategy is optimal when it attains the supremum of this quantity over all harvesting strategies. For a level $b > 0$, the local time $L(t,b)$ is the continuous non-decreasing process that increases only when $X^Z_t = b$ and keeps $X^Z$ in $(0,b]$ for $t > 0$; $Z^{b}$ denotes the strategy that harvests $(x-b)^+$ at time $0$ and then $L(t,b)$.

**Theorem.** The optimal strategy is the local-time push at a threshold $b^*$: harvest $(x - b^*)^+$ immediately and then $Z_t = L(t, b^*)$, the local time that reflects $X^Z$downward at $b^*$. The threshold $b^*$ is the unique zero of $f(x) = \int_0^x\big(\mu(y)y - \mu(x)x\big)m'(y)\,dy$, and the maximal long-run expected average yield is $\ell^* = \limsup_{T\to\infty}\frac1T\mathbb{E}_x[Z^{b^*}_T] = \mu(b^*)b^* = \frac{1}{S'(b^*)\,m((0,b^*))}$.

## Expansion

For the reflected process, the ratio ergodic theorem gives $Z^b_T/T \to \int \mu(y)y\,m(dy)/m((0,b))$, which an integration by parts identifies with $1/(S'(b)m((0,b)))$.

## Sources

- Luis H.R. Alvarez E., Alexandru Hening, "Optimal sustainable harvesting of populations in random environments", Stochastic Processes and their Applications 150 (2022), 678–698, <https://doi.org/10.1016/j.spa.2019.02.008>. Published version of arXiv:1807.02464, cited next; locators there refer to the arXiv version.
- Luis H. R. Alvarez E., Alexandru Hening, "Optimal sustainable harvesting of populations in random environments", arXiv (2018). Section 2, Theorem 2.1. <https://doi.org/10.48550/arXiv.1807.02464>
