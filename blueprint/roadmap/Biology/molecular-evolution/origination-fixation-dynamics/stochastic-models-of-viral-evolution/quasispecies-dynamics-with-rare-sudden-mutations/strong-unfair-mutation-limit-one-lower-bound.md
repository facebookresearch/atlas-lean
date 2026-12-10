# Strong unfair mutation: limit one, lower bound

This page considers two quasispecies with constant fitness under rare sudden mutations, in the strong unfair case. Here mutations go only from the fitter type to the less fit one, at a mean rate large enough to overcome selection. The page asks for the large-time limit of the expected frequency of the less fit type and for a lower bound on it.

**Model.** Two types $0$ and $1$ have constant fitnesses $f_0 > f_1 > 0$. Let $x_t \in [0,1]$ be the frequency of the less fit type $1$ at time $t$, so type $0$ has frequency $1 - x_t$, and let $\sigma = f_0 - f_1 > 0$. Instead of the continuous mutation term of the quasispecies equation, mutations from $i$ to $k$ ($i \ne k$) arrive as jumps of point processes $N^{ik}$. Each jump transfers a fixed proportion $\gamma_{ik} \in (0,1]$ of type $i$ to type $k$. With constant fitness each $N^{ik}$ is a Poisson process of rate $\lambda_{ik}f_i$, where the rates may vanish: $\lambda_{ik} \ge 0$ (so the process is well defined directly also when a rate is $0$). Write $\gamma_0 = \gamma_{01}$, $\gamma_1 = \gamma_{10}$, $\lambda_0 = \lambda_{01}$, $\lambda_1 = \lambda_{10}$, and $m_i = \lambda_i\gamma_i \ge 0$. The frequency then evolves by

$$dx_t = -\sigma x_t(1-x_t)\,dt + \gamma_0(1-x_{t^-})\,dN^{01}_t - \gamma_1 x_{t^-}\,dN^{10}_t,$$

and the expected frequency $u(x,t) = \mathbb E[x_t \mid x_0 = x]$ solves

$$\partial_t u + \sigma x(1-x)\,\partial_x u = \lambda_0 f_0\big[u(x + \gamma_0(1-x),t) - u\big] + \lambda_1 f_1\big[u((1-\gamma_1)x,t) - u\big], \qquad u(x,0) = x.$$

Write $\bar u(x) = \lim_{t\to\infty}u(x,t)$ for the large-time limit of the expected frequency.

**Proposition.** (*Strong unfair mutation*, $m_1 = 0$, $m_0 \ge \sigma/f_0$.) $\bar u = 1$, with $u(x,t) \ge 1 - \dfrac{1-x}{1 + \frac{\sigma(1-x)}{m_0f_0 - \sigma}\big(e^{(m_0f_0-\sigma)t} - 1\big)}$ if $m_0 > \sigma/f_0$ and $u(x,t) \ge 1 - \dfrac{1-x}{1 + \sigma(1-x)t}$ if $m_0 = \sigma/f_0$.

## Sources

- Anna Lisa Amadori, Antonella Calzolari, Roberto Natalini, Barbara Torti, "Rare mutations in evolutionary dynamics", *Journal of Differential Equations* 259 (2015), 6191–6214, <https://doi.org/10.1016/j.jde.2015.07.021>; preprint arXiv:1211.4170, <https://doi.org/10.48550/arXiv.1211.4170>. Numbering of the arXiv version: Section 4, Proposition 4.5 (Unfair mutation, strong case).
