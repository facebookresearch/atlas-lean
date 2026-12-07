# Persistence criterion for random matrix models

This page concerns interacting stage-structured species whose projection matrices depend on population densities and on a stationary random environment. It asks which conditions on the species' long-term growth rates at low density make all species persist in a stochastic sense.

Let $m$ interacting species have stage-structured densities $X_t^i \in \mathbb{R}_+^{n_i}$ (row vectors) and $X_t = (X_t^1,\dots,X_t^m) \in \mathbb{R}_+^n$, where $n = n_1 + \dots + n_m$, evolving by

$$
X_{t+1}^i = X_t^i\,A_i(\xi_{t+1}, X_t), \qquad i = 1,\dots,m,
$$

where $\xi_t$ is the state of the environment at time $t$ and $A_i(\xi,X)$ is the projection matrix of species $i$. The hypotheses are as follows. (H1) $(\xi_t)$ is an ergodic stationary sequence in a compact Polish space $E$. (H2) $(\xi,X) \mapsto A_i(\xi,X)$ is continuous into nonnegative $n_i \times n_i$ matrices. (H3) Each $A_i$ has the fixed sign pattern of a primitive matrix: there is a nonnegative primitive matrix $P_i$ such that an entry of $A_i(\xi,X)$ is zero exactly when the same entry of $P_i$ is zero. (H4) All trajectories eventually enter a compact set $S \subset \mathbb{R}_+^n$ and stay in it.

Write $\|x^i\| = \sum_j x^{ij}$ for the $\ell^1$-norm of $x^i$. Let $S_0 = \{x \in S : \prod_i \|x^i\| = 0\}$ (some species absent) and $S_\eta = \{x \in S : \min_i \|x^i\| \le \eta\}$. The long-term growth rate of species $i$ along the trajectory from $x$ is

$$
r_i(x) = \limsup_{t\to\infty} \frac1t \log\big\|A_i(\xi_1,X_0)A_i(\xi_2,X_1)\cdots A_i(\xi_t,X_{t-1})\big\|, \qquad X_0 = x .
$$

Given $X_0 = x$, the empirical occupation measure is $\Pi_t^x = \frac1t \sum_{s=1}^t \delta_{X_s}$, where $\delta_y$ is the Dirac measure at $y$. So $\Pi_t^x(B)$ is the fraction of times $1 \le s \le t$ with $X_s \in B$. The model is **stochastically persistent** if for every $\varepsilon > 0$ there is $\eta > 0$ such that, almost surely, $\Pi_t^x(S_\eta) \le \varepsilon$ for all large $t$ and all $x \in S \setminus S_0$.

An invariant probability measure is a Borel probability measure $\mu$ on $E \times S$ with two properties. Its marginal on $E$ is the law of $\xi_t$. If $(\xi_0, X_0)$ has law $\mu$, then $(\xi_t, X_t)$ has law $\mu$ for all $t \ge 0$. It is supported on $S_0$ when $\mu(E \times S_0) = 1$. It is ergodic when it is not a convex combination of two different invariant probability measures. For such $\mu$, the $\mu$-average of $r_i$ is $r_i(\mu) = \int \mathbb{E}[r_i(X_0) \mid X_0 = x, \xi_1 = \xi]\,\mu(d\xi,dx)$.

**Theorem.** Each of the following equivalent conditions implies stochastic persistence:

1. $\max_i r_i(\mu) > 0$ for every invariant probability measure $\mu$ supported on $S_0$, where $r_i(\mu)$ is the $\mu$-average of $r_i$;
2. there exist $p_1,\dots,p_m > 0$ with $\sum_i p_i\,r_i(\mu) > 0$ for every ergodic invariant measure supported on $S_0$;
3. there exist $p_1,\dots,p_m > 0$ with $\sum_i p_i\,r_i(x) > 0$ almost surely for every $x \in S_0$.

## Expansion

Because a present species is bounded, $r_i(x) \le 0$ whenever $x^i \ne 0$. So a positive growth rate can only occur at the boundary, where it measures invasion. The proof works with the skew-product random dynamical system. It shows that any weak limit of empirical occupation measures that charges $S_0$ would be an invariant measure on $S_0$ on which the average $\sum_i p_i r_i$ is nonpositive, and this contradicts condition 2. The equivalence of the three conditions uses the ergodic decomposition and a minimax argument. In applications, autocorrelation in prey density hinders predator invasion, and the spatial storage effect allows competing species to coexist regionally.

## Sources

- Gregory Roth, Sebastian J. Schreiber, "Persistence in fluctuating environments for interacting structured populations", arXiv (2013); Journal of Mathematical Biology (2014). Section 3 (Theorem 3.4). <https://doi.org/10.48550/arXiv.1304.1862>. Published version: Journal of Mathematical Biology 69(5) (2014), 1267–1317, <https://doi.org/10.1007/s00285-013-0739-6>; the locator above refers to the arXiv version.
