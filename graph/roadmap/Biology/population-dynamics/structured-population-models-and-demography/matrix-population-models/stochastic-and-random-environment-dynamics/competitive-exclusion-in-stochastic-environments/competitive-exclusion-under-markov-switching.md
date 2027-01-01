# Competitive exclusion under Markov switching

Can $n$ species that compete for fewer resources coexist when the environment switches at random times between finitely many states? This page gives a condition on the environments under which the answer is no, apart from one critical case.

Let $r(t)$ be a continuous-time Markov chain on $\mathcal{N} = \{1, \dots, N\}$ with irreducible generator $Q = (q_{uv})$ and invariant probability measure $\nu$. Here $q_{uv} \ge 0$ for $u \ne v$ is the rate of switching from environment $u$ to environment $v$, $q_{uu} = -\sum_{v \ne u} q_{uv}$, and $\nu = (\nu_1, \dots, \nu_N)$, where $\nu_k$ is the long-run fraction of time that $r$ spends in environment $k$. Between switches, $n$ species with densities $x = (x_1, \dots, x_n)$ follow the deterministic resource-competition dynamics of the current environment $u = r(t)$:

$$\frac{dx_i}{dt} = x_i\Big(-\alpha_i(r(t)) + \sum_{j=1}^m b_{ij}(r(t))\, R_j(x(t), r(t))\Big), \qquad i = 1, \dots, n.$$

Here $\alpha_i(u) \ge 0$ is the death rate of species $i$ in environment $u$ in the absence of any resource. $R_j(x, u)$ is the abundance of resource $j$, for $j = 1, \dots, m$, at densities $x$ in environment $u$. $b_{ij}(u) \ge 0$ is the efficiency of species $i$ in using resource $j$ in environment $u$. All resources eventually get exhausted: $R_j(x, u) = \bar R_j(u) - F_j(x, u)$, where $\bar R_j(u)$ is the maximal abundance of resource $j$ and $F_j(\cdot, u)$ is an unbounded positive function of the densities with $F_j(0, u) = 0$. $\|x\|$ is the norm of $x$. The pair $(x(t), r(t))$ is a piecewise deterministic Markov process.

A vector $c = (c_1, \dots, c_n)$ is a vector of real numbers, where $c_i$ is the weight it gives to species $i$. It solves the resource system of environment $u$ when $\sum_{i=1}^n c_i b_{ij}(u) = 0$ for $j = 1, \dots, m$. At least one species goes extinct when, from every initial state in $(0, \infty)^n$, $\limsup_{t \to \infty} t^{-1} \ln \min_i x_i(t) < 0$. This means that the smallest density tends to zero at an exponential rate.

**Theorem.** Suppose $m < n$, all resources eventually get exhausted, $\lim_{\|x\| \to \infty}\big(-\alpha_i(u) + \sum_j b_{ij}(u) R_j(x, u)\big) < 0$ for all $i$ and $u$, and there is one nonzero vector $c = (c_1, \dots, c_n)$ with $\sum_{i=1}^n c_i b_{ij}(u) = 0$ for all $j$ and simultaneously for all environments $u \in \mathcal{N}$. Then, with probability one, at least one species goes extinct, except possibly in the critical case $\sum_{i=1}^n c_i \sum_{k=1}^N \alpha_i(k)\nu_k = 0$.

[Coexistence of two competitors by switching](coexistence-of-two-competitors-by-switching.md) shows that the common null vector cannot be dropped. The constant-environment counterpart, in which a common null vector always exists because the coefficients do not switch, is [competitive exclusion under linear white noise](stochastic-competitive-exclusion-with-linear-white-noise.md). It is a comparison, not a prerequisite.

## Remarks

The source's claims beyond the statement above. When the switching between environments is fast, the switched dynamics are approximated by the mixed deterministic dynamics $\frac{d\bar x_i}{dt} = \bar x_i \sum_{u \in \mathcal{N}} \nu_u\Big(-\alpha_i(u) + \sum_{j=1}^m b_{ij}(u)\, R_j(\bar x, u)\Big)$, in which the rates are averaged against $\nu$ (Section 5, equation (5.4)).

## Sources

- A. Hening and D. H. Nguyen, The competitive exclusion principle in stochastic environments, *J. Math. Biol.* 80 (2020), 1323–1351, <https://doi.org/10.1007/s00285-019-01464-y>; preprint arXiv:1810.00954. Section 5, equation (5.4) and Theorem 5.1 (preprint numbering).
