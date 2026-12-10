# Upper bound on expected average harvesting yield

This page asks how large the long-run expected average harvest of a population following a one-dimensional diffusion can be under any harvesting strategy, and how the threshold that governs the answer is characterized.

**Setting.** An unharvested population density follows

$$dX_t = X_t\mu(X_t)\,dt + \sigma(X_t)\,dB_t,$$

where $B$ is a standard one-dimensional Brownian motion, with continuous $\mu, \sigma$ on $(0,\infty)$, $\sigma > 0$ and the Engelbert–Schmidt local integrability condition, so that weak solutions exist and are unique; both boundaries $0$ and $\infty$ are unattainable (natural or entrance: no extinction, no explosion). Let $S'(x) = \exp\big(-\int_c^x 2\mu(y)y/\sigma^2(y)\,dy\big)$, with $c > 0$ an arbitrary constant, be the scale density and $m'(x) = 2/(\sigma^2(x)S'(x))$ the speed density; the speed measure gives $m((a,b)) = \int_a^b m'(y)\,dy$. A harvesting strategy (an admissible strategy) is a non-decreasing, right-continuous process $Z$ adapted to the filtration of $B$, with $Z_{0-} = 0$ (the cumulative harvest), giving

$$dX^Z_t = X^Z_t\mu(X^Z_t)\,dt + \sigma(X^Z_t)\,dB_t - dZ_t, \qquad X^Z_0 = x > 0,$$

and $\mathbb{E}_x$ denotes expectation for this initial density. Assume (A1) $\mu$ is non-increasing with $\mu(0+) > \eta$ and $\mu(\infty) < -\eta$ for some $\eta > 0$; (A2) $x\mu(x)$ has a unique maximizer $\hat x$, increasing before and decreasing after it; (A3) $m((x,y))$ stays finite as $x \downarrow 0$. The generator of $X$ is $\mathcal{A} = \frac12\sigma^2(x)\frac{d^2}{dx^2} + \mu(x)x\frac{d}{dx}$.

**Lemma.** The threshold $b^*$ is the unique zero of $f(x) = \int_0^x\big(\mu(y)y - \mu(x)x\big)m'(y)\,dy$; it satisfies $\ell^* := \mu(b^*)b^* = \frac{1}{S'(b^*)\,m((0,b^*))} = \sup_{b > 0}\frac{1}{S'(b)\,m((0,b))}$, and $\liminf_{T\to\infty}\frac1T\mathbb{E}_x\int_0^T dZ_s \le \ell^*$ for every admissible $Z$. Moreover $b^* \in (\hat x, x_0)$ with $x_0 = \inf\{x : \mu(x) \le 0\}$: for $x \le \hat x$ every term of $f(x)$ is negative, so the zero of $f$ lies above $\hat x$, and the yield bound $\mu(b^*)b^*$ is below the deterministic maximum sustainable yield $\mu(\hat x)\hat x$.

## Expansion

A verification lemma shows that any $C^2$ function $v$ with $v' \ge 1$ and $\mathcal{A}v \le \ell$ bounds the expected average yield by $\ell$, via Itô's formula applied to $v(X^Z)$: each unit harvested lowers $v$ by at least one unit while the drift raises it by at most $\ell$. Solving the free-boundary problem $\frac{d}{dx}(u'/S') = \ell m'$ on $(0,b)$ with $u'(0+)/S'(0+) = 0$ and smooth fit $u'(b) = 1$, $u''(b) = 0$ yields $\ell = 1/(S'(b)m((0,b))) = \mu(b)b$, and maximizing over $b$ gives the zero of $f$.

## Sources

- Luis H.R. Alvarez E., Alexandru Hening, "Optimal sustainable harvesting of populations in random environments", Stochastic Processes and their Applications 150 (2022), 678–698, <https://doi.org/10.1016/j.spa.2019.02.008>. Published version of arXiv:1807.02464, cited next; locators there refer to the arXiv version.
- Luis H. R. Alvarez E., Alexandru Hening, "Optimal sustainable harvesting of populations in random environments", arXiv (2018). Section 2, Lemma 2.2. <https://doi.org/10.48550/arXiv.1807.02464>
