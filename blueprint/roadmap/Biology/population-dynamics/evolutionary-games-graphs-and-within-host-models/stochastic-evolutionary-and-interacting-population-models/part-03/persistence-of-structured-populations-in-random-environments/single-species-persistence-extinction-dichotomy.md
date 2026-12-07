# Single-species persistence–extinction dichotomy

This page concerns a single stage-structured species in a stationary random environment, whose projection-matrix entries do not increase with density. It asks how the long-term growth rate of the species when rare decides between persistence and extinction.

Let one species have stage-structured densities $X_t \in \mathbb{R}_+^n$ (a row vector) evolving by

$$
X_{t+1} = X_t\,A(\xi_{t+1}, X_t),
$$

where $\xi_t$ is the state of the environment at time $t$ and $A(\xi,x)$ is the projection matrix. This is the case $m = 1$, $A = A_1$, of a model of $m$ interacting species. The hypotheses are as follows. (H1) $(\xi_t)$ is an ergodic stationary sequence in a compact Polish space $E$. (H2) $(\xi,x) \mapsto A(\xi,x)$ is continuous into nonnegative $n \times n$ matrices. (H3) $A$ has the fixed sign pattern of a primitive matrix: there is a nonnegative primitive matrix $P$ such that an entry of $A(\xi,x)$ is zero exactly when the same entry of $P$ is zero. (H4) All trajectories eventually enter a compact set $S \subset \mathbb{R}_+^n$ and stay in it.

The entries of $A(\xi,x)$ are non-increasing in $x$ when each entry is a non-increasing function of $x$ for the componentwise order on $\mathbb{R}_+^n$. Write $\|x\| = \sum_j x^j$, $S_0 = \{x \in S : \|x\| = 0\}$ and $S_\eta = \{x \in S : \|x\| \le \eta\}$. The long-term growth rate along the trajectory from $x$ is

$$
r_1(x) = \limsup_{t\to\infty} \frac1t \log\big\|A(\xi_1,X_0)A(\xi_2,X_1)\cdots A(\xi_t,X_{t-1})\big\|, \qquad X_0 = x .
$$

So $r_1(0)$ is the long-term growth rate from the extinction state $x = 0$. There $X_t = 0$ for all $t$, so the product is $A(\xi_1,0)\cdots A(\xi_t,0)$. Given $X_0 = x$, the empirical occupation measure is $\Pi_t^x = \frac1t \sum_{s=1}^t \delta_{X_s}$, where $\delta_y$ is the Dirac measure at $y$. The population is **stochastically persistent** if for every $\varepsilon > 0$ there is $\eta > 0$ such that, almost surely, $\Pi_t^x(S_\eta) \le \varepsilon$ for all large $t$ and all $x \in S \setminus S_0$.

**Theorem.** Assume (H1)–(H4). If $m = 1$ and the entries of $A(\xi,x)$ are non-increasing in $x$, then the population is stochastically persistent when $r_1(0) > 0$ and converges to $0$ almost surely when $r_1(0) < 0$.

## Sources

- Gregory Roth, Sebastian J. Schreiber, "Persistence in fluctuating environments for interacting structured populations", arXiv (2013); Journal of Mathematical Biology (2014). Section 5 (Theorem 5.1). <https://doi.org/10.48550/arXiv.1304.1862>. Published version: Journal of Mathematical Biology 69(5) (2014), 1267–1317, <https://doi.org/10.1007/s00285-013-0739-6>; the locator above refers to the arXiv version.
