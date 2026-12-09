# Expected frequency exceeds the quasispecies flow

This page considers two quasispecies with constant fitness. It compares two quantities for the less fit type: its expected frequency when mutations arrive as rare sudden jumps, and its frequency under the deterministic quasispecies flow with the same mean mutation rates.

**Model.** Two types $0$ and $1$ have constant fitnesses $f_0 > f_1 > 0$. Let $x_t \in [0,1]$ be the frequency of the less fit type $1$ at time $t$, so type $0$ has frequency $1 - x_t$, and let $\sigma = f_0 - f_1 > 0$. Instead of the continuous mutation term of the quasispecies equation, mutations from $i$ to $k$ ($i \ne k$) arrive as jumps of point processes $N^{ik}$. Each jump transfers a fixed proportion $\gamma_{ik} \in (0,1]$ of type $i$ to type $k$. With constant fitness each $N^{ik}$ is a Poisson process of rate $\lambda_{ik}f_i$, where the rates may vanish: $\lambda_{ik} \ge 0$ (so the process is well defined directly also when a rate is $0$). Write $\gamma_0 = \gamma_{01}$, $\gamma_1 = \gamma_{10}$, $\lambda_0 = \lambda_{01}$, $\lambda_1 = \lambda_{10}$, and $m_i = \lambda_i\gamma_i \ge 0$. The frequency then evolves by

$$dx_t = -\sigma x_t(1-x_t)\,dt + \gamma_0(1-x_{t^-})\,dN^{01}_t - \gamma_1 x_{t^-}\,dN^{10}_t,$$

and the expected frequency $u(x,t) = \mathbb E[x_t \mid x_0 = x]$ solves

$$\partial_t u + \sigma x(1-x)\,\partial_x u = \lambda_0 f_0\big[u(x + \gamma_0(1-x),t) - u\big] + \lambda_1 f_1\big[u((1-\gamma_1)x,t) - u\big], \qquad u(x,0) = x.$$

The comparison object is the deterministic quasispecies flow $X(x,t)$. This is the value at time $t$ of the solution of $\dot x = -\sigma x(1-x) + m_0f_0(1-x) - m_1f_1x$ started at $x$.

**Proposition.** $1 \ge u(x,t) \ge X(x,t)$ for all $x \in [0,1]$, $t \ge 0$: rare sudden mutations raise the expected frequency of the less fit type relative to the quasispecies equation with the same mean mutation rates.

## Expansion

Along the characteristics of the replicator drift the Kolmogorov equation becomes an integral equation, giving the mild solution; the jump operator is monotone, which yields the comparison principle. Since $x \mapsto u(x,t)$ is convex (its second derivative is nonnegative), Jensen's inequality shows that replacing the jump by its mean, which is what the deterministic quasispecies term does, can only lower the expected frequency, giving $u \ge X$.

## Sources

- Anna Lisa Amadori, Antonella Calzolari, Roberto Natalini, Barbara Torti, "Rare mutations in evolutionary dynamics", *Journal of Differential Equations* 259 (2015), 6191–6214, <https://doi.org/10.1016/j.jde.2015.07.021>; preprint arXiv:1211.4170, <https://doi.org/10.48550/arXiv.1211.4170>. Numbering of the arXiv version: Section 4, Proposition 4.2.
