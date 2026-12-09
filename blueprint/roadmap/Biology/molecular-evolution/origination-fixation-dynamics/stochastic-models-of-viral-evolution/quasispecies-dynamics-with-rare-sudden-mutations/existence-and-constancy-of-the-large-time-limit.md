# Existence and constancy of the large-time limit

This page considers the expected frequency of the less fit of two quasispecies with constant fitness when mutations arrive as rare sudden jumps. It studies the behaviour of that frequency as time goes to infinity: whether a limit exists, and when the limit does not depend on the initial frequency.

**Model.** Two types $0$ and $1$ have constant fitnesses $f_0 > f_1 > 0$. Let $x_t \in [0,1]$ be the frequency of the less fit type $1$ at time $t$, so type $0$ has frequency $1 - x_t$, and let $\sigma = f_0 - f_1 > 0$. Instead of the continuous mutation term of the quasispecies equation, mutations from $i$ to $k$ ($i \ne k$) arrive as jumps of point processes $N^{ik}$. Each jump transfers a fixed proportion $\gamma_{ik} \in (0,1]$ of type $i$ to type $k$. With constant fitness each $N^{ik}$ is a Poisson process of rate $\lambda_{ik}f_i$, where the rates may vanish: $\lambda_{ik} \ge 0$ (so the process is well defined directly also when a rate is $0$). Write $\gamma_0 = \gamma_{01}$, $\gamma_1 = \gamma_{10}$, $\lambda_0 = \lambda_{01}$, $\lambda_1 = \lambda_{10}$, and $m_i = \lambda_i\gamma_i \ge 0$. The frequency then evolves by

$$dx_t = -\sigma x_t(1-x_t)\,dt + \gamma_0(1-x_{t^-})\,dN^{01}_t - \gamma_1 x_{t^-}\,dN^{10}_t,$$

and the expected frequency $u(x,t) = \mathbb E[x_t \mid x_0 = x]$ solves

$$\partial_t u + \sigma x(1-x)\,\partial_x u = \lambda_0 f_0\big[u(x + \gamma_0(1-x),t) - u\big] + \lambda_1 f_1\big[u((1-\gamma_1)x,t) - u\big], \qquad u(x,0) = x.$$

**Proposition.** $\bar u(x) = \lim_{t\to\infty}u(x,t)$ exists for every $x$, and is constant if $m_1 > 0$, or if $m_1 = 0$ and $m_0 \ge \sigma/f_0$.

## Sources

- Anna Lisa Amadori, Antonella Calzolari, Roberto Natalini, Barbara Torti, "Rare mutations in evolutionary dynamics", *Journal of Differential Equations* 259 (2015), 6191–6214, <https://doi.org/10.1016/j.jde.2015.07.021>; preprint arXiv:1211.4170, <https://doi.org/10.48550/arXiv.1211.4170>. Numbering of the arXiv version: Section 4, Proposition 4.3.
