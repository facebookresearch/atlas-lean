# Kolmogorov equation for expected frequencies under rare sudden mutations

This page concerns selection–mutation dynamics of several types in which mutations arrive as rare sudden jumps rather than as a continuous flux. It asks whether the frequency process is well defined, and which equation the expected frequencies solve.

**Model.** Types $0,\dots,D$ have frequencies $x_t$ on the simplex $S$ and nonnegative Lipschitz fitness functions $f_k(x)$, with $f(x) = (f_0(x),\dots,f_D(x)) \ne 0$ on the simplex, and $\bar f(x) = \sum_k f_k(x)x_k$ is the mean fitness. Instead of the continuous mutation term of the quasispecies equation, mutations from $i$ to $k$ arrive as jumps of point processes $N^{ik}$ with intensity $\lambda_{ik}f_i(x_{t^-})$, where $\lambda_{ik} > 0$, each transferring a fixed proportion $\gamma_{ik} \in (0,1]$ of type $i$ to type $k$:

$$dx^k_t = \big(f_k(x_t) - \bar f(x_t)\big)x^k_t\,dt + \sum_{i\ne k}\gamma_{ik}x^i_{t^-}\,dN^{ik}_t - \sum_{i\ne k}\gamma_{ki}x^k_{t^-}\,dN^{ki}_t.$$

Write $a_k(x) = -(f_k(x) - \bar f(x))x_k$, $e_j$ for the $j$-th unit vector, and

$$\mathcal J\phi(x) = \sum_{i\ne j}\lambda_{ij}f_i(x)\big[\phi(x + \gamma_{ij}x_i(e_j - e_i)) - \phi(x)\big].$$

**Theorem.**

1. The frequency process is well defined in law for all $t \ge 0$.
2. The expected frequencies $u_k(x,t) = \mathbb E[x^k_t \mid x_0 = x]$ solve the nonlocal first-order Kolmogorov equation $\partial_t u_k + a(x)\cdot\nabla u_k = \mathcal J u_k$ for $x \in S$, $t > 0$, with $u_k(x,0) = x_k$.
3. This equation has a unique global mild solution, which coincides with its viscosity solution.
4. Its viscosity sub- and supersolutions satisfy a comparison principle: if $u(x,0) \le v(x,0)$ for all $x$, then $u \le v$ for all $t > 0$.
5. Its solution is Lipschitz continuous in $x$ for every fixed $t > 0$.

## Sources

- Anna Lisa Amadori, Antonella Calzolari, Roberto Natalini, Barbara Torti, "Rare mutations in evolutionary dynamics", *Journal of Differential Equations* 259 (2015), 6191–6214, <https://doi.org/10.1016/j.jde.2015.07.021>; preprint arXiv:1211.4170, <https://doi.org/10.48550/arXiv.1211.4170>. Numbering of the arXiv version: Section 2, Proposition 2.1; Section 3, Propositions 3.1–3.5.
