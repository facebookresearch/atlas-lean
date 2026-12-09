# Fair mutation: limit zero, two-sided bounds

This page considers two quasispecies with constant fitness under rare sudden mutations, in the fair case where mutations go only from the less fit type to the fitter one. It asks for the large-time limit of the expected frequency of the less fit type and for explicit bounds on that frequency at every time.

**Model.** Two types $0$ and $1$ have constant fitnesses $f_0 > f_1 > 0$. Let $x_t \in [0,1]$ be the frequency of the less fit type $1$ at time $t$, so type $0$ has frequency $1 - x_t$, and let $\sigma = f_0 - f_1 > 0$. Instead of the continuous mutation term of the quasispecies equation, mutations from $i$ to $k$ ($i \ne k$) arrive as jumps of point processes $N^{ik}$. Each jump transfers a fixed proportion $\gamma_{ik} \in (0,1]$ of type $i$ to type $k$. With constant fitness each $N^{ik}$ is a Poisson process of rate $\lambda_{ik}f_i$, where the rates may vanish: $\lambda_{ik} \ge 0$ (so the process is well defined directly also when a rate is $0$). Write $\gamma_0 = \gamma_{01}$, $\gamma_1 = \gamma_{10}$, $\lambda_0 = \lambda_{01}$, $\lambda_1 = \lambda_{10}$, and $m_i = \lambda_i\gamma_i \ge 0$. The frequency then evolves by

$$dx_t = -\sigma x_t(1-x_t)\,dt + \gamma_0(1-x_{t^-})\,dN^{01}_t - \gamma_1 x_{t^-}\,dN^{10}_t,$$

and the expected frequency $u(x,t) = \mathbb E[x_t \mid x_0 = x]$ solves

$$\partial_t u + \sigma x(1-x)\,\partial_x u = \lambda_0 f_0\big[u(x + \gamma_0(1-x),t) - u\big] + \lambda_1 f_1\big[u((1-\gamma_1)x,t) - u\big], \qquad u(x,0) = x.$$

Write $\bar u(x) = \lim_{t\to\infty}u(x,t)$ for the large-time limit of the expected frequency.

**Proposition.** (*Fair mutation*, $m_0 = 0 < m_1$.) $\bar u = 0$, and

$$\frac{x\,e^{-\sigma t}}{1 - x(1-e^{-\sigma t})} \ \ge\ u(x,t) \ \ge\ \frac{x\,e^{-(\sigma + m_1f_1)t}}{1 - \frac{\sigma x}{\sigma + m_1f_1}\big(1 - e^{-(\sigma + m_1f_1)t}\big)}$$

for $x \in [0,1]$, $t \ge 0$.

## Expansion

The explicit bounds come from comparing $u$ with logistic-type sub- and supersolutions whose rates bracket the effective selection $\sigma$ and the combined rate $\sigma + m_1f_1$.

## Sources

- Anna Lisa Amadori, Antonella Calzolari, Roberto Natalini, Barbara Torti, "Rare mutations in evolutionary dynamics", *Journal of Differential Equations* 259 (2015), 6191–6214, <https://doi.org/10.1016/j.jde.2015.07.021>; preprint arXiv:1211.4170, <https://doi.org/10.48550/arXiv.1211.4170>. Numbering of the arXiv version: Section 4, Proposition 4.4 (Fair mutation).
