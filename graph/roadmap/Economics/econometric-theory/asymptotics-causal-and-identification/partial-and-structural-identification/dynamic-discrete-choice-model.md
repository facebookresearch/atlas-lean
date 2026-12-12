# Single-agent dynamic discrete choice model

In the single-agent dynamic discrete choice model a forward-looking agent picks one of finitely many actions each period to maximize expected discounted utility, given an observed Markov state and additively separable private shocks with a known distribution.

**Setting.** Actions $A=\{0,1,\dots,J\}$ with $J\ge 1$; an observed state $x_t$ in a finite set $X$; a discount factor $\beta\in[0,1)$; shocks $\varepsilon_t=(\varepsilon_t(0),\dots,\varepsilon_t(J))$, independent and identically distributed over time with a known absolutely continuous law $G$ on $\mathbb{R}^{J+1}$ with finite mean. Conditional independence: $x_{t+1}$ given $(x_t,\varepsilon_t,a_t)$ has law $F(\cdot\mid x_t,a_t)$ and $\varepsilon_{t+1}$ is independent of $(x_{t+1},x_t,\varepsilon_t,a_t)$.

**Definition (Dynamic discrete choice model).** The agent maximizes $\mathbb{E}\sum_{t\ge 0}\beta^t[u(x_t,a_t)+\varepsilon_t(a_t)]$. The integrated value function $\bar V$ and conditional value functions $v$ solve

$$
\bar V(x)=\int\max_{a\in A}\{v(x,a)+\varepsilon(a)\}\,dG(\varepsilon),\qquad v(x,a)=u(x,a)+\beta\sum_{x'\in X}\bar V(x')F(x'\mid x,a),
$$

and the conditional choice probabilities are

$$
p(a\mid x)=\Pr_G\Big(v(x,a)+\varepsilon(a)\ge v(x,b)+\varepsilon(b)\ \text{for all } b\in A\Big).
$$

**Conventions.** Ties have probability zero because $G$ is continuous. For independent standard type-I extreme-value shocks across actions, $p(a\mid x)=\exp v(x,a)/\sum_{b}\exp v(x,b)$. The primitives are $(u,\beta,G,F)$; the data reveal $p$ and $F$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [J. Rust, Optimal Replacement of GMC Bus Engines: An Empirical Model of Harold Zurcher, Econometrica 55 (1987), 999ff.](https://doi.org/10.2307/1911259)
