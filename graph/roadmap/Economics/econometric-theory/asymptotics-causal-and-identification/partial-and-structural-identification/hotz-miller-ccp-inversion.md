# Hotz-Miller conditional choice probability inversion

Hotz and Miller showed that in dynamic discrete choice models with additive shocks of known continuous law, differences in conditional value functions are a known invertible function of conditional choice probabilities, so dynamic models can be estimated without solving the dynamic program.

**Setting.** The single-agent dynamic discrete choice model with actions $\{0,\dots,J\}$, finite state space, shocks with known absolutely continuous law $G$ of full support on $\mathbb{R}^{J+1}$ and finite mean, conditional value functions $v(x,a)$ and choice probabilities $p(a\mid x)>0$. Let $\Delta v(x)=(v(x,a)-v(x,0))_{a=1}^J$ and $\mathcal P$ the interior of the probability simplex in $\mathbb{R}^{J+1}$.

**Theorem (Hotz and Miller 1993).** The map $Q:\mathbb{R}^J\to\mathcal P$ sending $\Delta v(x)$ to $p(\cdot\mid x)$ is a bijection, so there is a known function $\psi=Q^{-1}$ with $\Delta v(x)=\psi(p(\cdot\mid x))$. Moreover the expected maximal shock correction $\bar V(x)-v(x,0)$ is a known function of $p(\cdot\mid x)$. For independent standard type-I extreme-value shocks across actions,

$$
v(x,a)-v(x,0)=\log\frac{p(a\mid x)}{p(0\mid x)},\qquad \bar V(x)=v(x,0)+\gamma-\log p(0\mid x),
$$

with $\gamma$ the Euler constant. Substituting into the Bellman equation expresses value functions through CCPs and transitions, which enables two-step CCP estimation.

## Expansion

- Write $p(\cdot\mid x)$ as the gradient of the social surplus function $S(\Delta v)=\int\max_a\{\Delta v_a+\varepsilon(a)\}dG$ with $\Delta v_0=0$.
- Show $S$ is strictly convex with gradient onto the open simplex under full support, giving invertibility.
- Derive the extreme value closed forms and the representation of the integrated value function through CCPs.

## Depends on

- [Single-agent dynamic discrete choice model](dynamic-discrete-choice-model.md)

## Proof depends on

None.

## Sources

- V. J. Hotz and R. A. Miller, Conditional choice probabilities and the estimation of dynamic models, Review of Economic Studies 60(3) (1993); original paper, cited without a link.
- [Related record: J. Rust, Optimal Replacement of GMC Bus Engines: An Empirical Model of Harold Zurcher, Econometrica 55 (1987), the model framework](https://doi.org/10.2307/1911259)
- [Related record: T. Magnac and D. Thesmar, Identifying Dynamic Discrete Decision Processes, Econometrica 70 (2002), 801-816, which applies this inversion](https://doi.org/10.1111/1468-0262.00306)
