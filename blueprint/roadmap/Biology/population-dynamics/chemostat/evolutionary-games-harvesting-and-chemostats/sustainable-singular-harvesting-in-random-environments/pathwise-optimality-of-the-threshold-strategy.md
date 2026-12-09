# Pathwise optimality of the threshold strategy

This page asks whether the threshold harvesting strategy stays best when yields are compared path by path rather than in expectation: whether any harvesting strategy can collect a larger long-run average harvest along almost every path.

**Setting.** An unharvested population density follows

$$dX_t = X_t\mu(X_t)\,dt + \sigma(X_t)\,dB_t,$$

where $B$ is a standard one-dimensional Brownian motion, with continuous $\mu, \sigma$ on $(0,\infty)$, $\sigma > 0$ and the Engelbert–Schmidt local integrability condition, so that weak solutions exist and are unique; both boundaries $0$ and $\infty$ are unattainable (natural or entrance: no extinction, no explosion). Let $S'(x) = \exp\big(-\int_c^x 2\mu(y)y/\sigma^2(y)\,dy\big)$, with $c > 0$ an arbitrary constant, be the scale density and $m'(x) = 2/(\sigma^2(x)S'(x))$ the speed density; the speed measure gives $m((a,b)) = \int_a^b m'(y)\,dy$. A harvesting strategy (an admissible strategy) is a non-decreasing, right-continuous process $Z$ adapted to the filtration of $B$, with $Z_{0-} = 0$ (the cumulative harvest), giving

$$dX^Z_t = X^Z_t\mu(X^Z_t)\,dt + \sigma(X^Z_t)\,dB_t - dZ_t, \qquad X^Z_0 = x > 0.$$

Assume (A1) $\mu$ is non-increasing with $\mu(0+) > \eta$ and $\mu(\infty) < -\eta$ for some $\eta > 0$; (A2) $x\mu(x)$ has a unique maximizer $\hat x$, increasing before and decreasing after it; (A3) $m((x,y))$ stays finite as $x \downarrow 0$. The generator of $X$ is $\mathcal{A} = \frac12\sigma^2(x)\frac{d^2}{dx^2} + \mu(x)x\frac{d}{dx}$.

Let $b^*$ be the unique zero of $f(x) = \int_0^x\big(\mu(y)y - \mu(x)x\big)m'(y)\,dy$ and $\ell^* = \mu(b^*)b^* = 1/(S'(b^*)m((0,b^*)))$ the maximal long-run expected average yield. $Z^{b^*}$ is the reflection policy at $b^*$: it harvests $(x-b^*)^+$ at time $0$ and then the local time $L(t,b^*)$, the continuous non-decreasing process that increases only when $X^Z_t = b^*$ and keeps $X^Z$ in $(0,b^*]$. Pathwise uniqueness means that solutions of the unharvested equation are pathwise unique; a Yamada–Watanabe modulus for $\sigma$ is an increasing function $\rho$ with $|\sigma(x)-\sigma(y)| \le \rho(|x-y|)$ for all $x, y > 0$ and $\int_{0+}\rho^{-2}(z)\,dz = +\infty$; the invariant probability measure is one for the unharvested process $X$ on $(0,\infty)$; and the value function $v:\mathbb{R}_+\to\mathbb{R}_+$ is a twice continuously differentiable function with $v' \ge 1$ and $\mathcal{A}v \le \ell^*$. Square-integrable with respect to the speed measure means $\int_0^\infty (\sigma v')^2(x)\,m'(x)\,dx < \infty$.

**Theorem.** Under pathwise uniqueness and a Yamada–Watanabe modulus for $\sigma$, existence of an invariant probability measure, and, for the value function $v$, $\sigma v'$ non-decreasing and square-integrable with respect to the speed measure, every admissible strategy satisfies $\liminf_{T\to\infty} Z_T/T \le \ell^* = \lim_{T\to\infty} Z^{b^*}_T/T$ almost surely.

## Expansion

Itô's formula applied to $v(X^Z)$ controls the harvest: each unit harvested lowers $v$ by at least one unit while the drift raises it by at most $\ell^*$. A comparison theorem keeps harvested paths below unharvested ones. For the process reflected at $b^*$, the ratio ergodic theorem gives $Z^{b^*}_T/T \to \int \mu(y)y\,m(dy)/m((0,b^*))$, which an integration by parts identifies with $1/(S'(b^*)m((0,b^*)))$.

## Sources

- Luis H.R. Alvarez E., Alexandru Hening, "Optimal sustainable harvesting of populations in random environments", Stochastic Processes and their Applications 150 (2022), 678–698, <https://doi.org/10.1016/j.spa.2019.02.008>. Published version of arXiv:1807.02464, cited next; locators there refer to the arXiv version.
- Luis H. R. Alvarez E., Alexandru Hening, "Optimal sustainable harvesting of populations in random environments", arXiv (2018). Section 2, Theorem 2.2. <https://doi.org/10.48550/arXiv.1807.02464>
