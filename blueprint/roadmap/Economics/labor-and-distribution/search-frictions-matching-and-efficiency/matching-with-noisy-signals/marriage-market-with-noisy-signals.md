
# Marriage market with noisy signals

Time is discrete, and future utility is discounted by $\beta \in (0, 1)$. There is a unit measure of women, with types $x \in [\underline x, \bar x]$, $0 < \underline x < \bar x$, distributed with a continuous positive density $f$, and a unit measure of men, with types $y \in [\underline y, \bar y]$, $0 < \underline y < \bar y$, distributed with a continuous positive density $g$.

- **Signals.** When a man meets a woman of type $x$, he observes a signal $\theta \in [\underline\theta, \bar\theta]$ with density $m(\theta \mid x)$ and distribution function $M(\theta \mid x)$; she observes a signal $\omega \in [\underline\omega, \bar\omega]$ with density $n(\omega \mid y)$ and distribution function $N(\omega \mid y)$, where $y$ is his type. The densities are continuous and positive on their supports, $M(\theta \mid x)$ is differentiable in $x$ and $N(\omega \mid y)$ in $y$ with uniformly bounded derivatives, and both families have the strict monotone likelihood ratio property:

    $$m(\theta' \mid x')\, m(\theta \mid x) > m(\theta \mid x')\, m(\theta' \mid x)$$

    for $\theta' > \theta$ and $x' > x$, and likewise for $n$.

- **Meetings and marriage.** Every period, men and women meet randomly in pairs. Each privately observes a signal of the other and they simultaneously accept or reject. They marry, and leave the market, if and only if both accept; departing agents are replaced by agents of the same types. A single agent receives $0$ per period; a woman of type $x$ married to a man of type $y$ receives $y$ per period, and he receives $x$.
- **Strategies.** A stationary strategy of a woman of type $x$ is a measurable $\sigma_x \colon [\underline\omega, \bar\omega] \to \{0, 1\}$, with acceptance set $\Lambda_x = \{\omega : \sigma_x(\omega) = 1\}$; a stationary strategy of a man of type $y$ is a measurable $\sigma_y \colon [\underline\theta, \bar\theta] \to \{0, 1\}$, with acceptance set $\Xi_y = \{\theta : \sigma_y(\theta) = 1\}$. A strategy is a *reservation-signal* strategy with threshold $\hat\theta(y)$ if $\sigma_y(\theta) = 1$ exactly when $\theta \ge \hat\theta(y)$, and similarly with threshold $\hat\omega(x)$ for women.
- **Equilibrium.** A *matching equilibrium* is a profile of stationary strategies $(\sigma^*_x, \sigma^*_y)$ such that, for almost every type, the type's strategy maximizes its expected discounted utility among all strategies, stationary or not, given the strategies of the other population.

Given the women's stationary profile, write $m(\theta) = \int_{\underline x}^{\bar x} m(\theta \mid x) f(x)\, dx$ and $k(x \mid \theta) = m(\theta \mid x) f(x)/m(\theta)$ for the posterior density of a partner's type. The probability that a man of type $y$ who observes $\theta$ is accepted, and his expected discounted payoff from marriage given that he is accepted, are

$$a(\theta, y) = \int_{\underline x}^{\bar x} \int_{\Lambda_x} n(\omega \mid y)\, d\omega\, k(x \mid \theta)\, dx, \qquad \gamma(\theta, y) = \int_{\underline x}^{\bar x} \frac{x}{1 - \beta}\, \frac{\int_{\Lambda_x} n(\omega \mid y)\, d\omega\; k(x \mid \theta)}{a(\theta, y)}\, dx,$$

and his problem is the functional equation

$$v(\theta, y) = \max\bigl\{a(\theta, y)\, \gamma(\theta, y) + \bigl(1 - a(\theta, y)\bigr)\, \beta \Psi(y),\ \beta \Psi(y)\bigr\}, \qquad \Psi(y) = \int_{\underline\theta}^{\bar\theta} v(\theta, y)\, m(\theta)\, d\theta.$$

The woman's quantities $b(\omega, x)$, $\alpha(\omega, x)$ and $\Phi(x)$ are defined symmetrically from the men's profile, with $l(y \mid \omega) = n(\omega \mid y) g(y)/n(\omega)$ and $n(\omega) = \int_{\underline y}^{\bar y} n(\omega \mid y) g(y)\, dy$. A matching equilibrium in reservation-signal strategies is *trivial* if $\hat\theta(y) = \bar\theta$ and $\hat\omega(x) = \bar\omega$ for all types, so that no one marries, and *nontrivial* otherwise.

## Expansion

Statement prerequisites:

None: the model is stated directly; it uses no other page of the graph.

Proof prerequisites:

None: this page is a definition and states no result to prove.

## Sources
- H. Chade, "Matching with noise and the acceptance curse", *Journal of Economic Theory* 129(1):81–113, 2006, <https://doi.org/10.1016/j.jet.2005.01.008> (version read: the typeset journal article): Section 2 (the model and the definition of a matching equilibrium) and Section 3.1, the functional equations (1) and (5) with the quantities defined after them.
