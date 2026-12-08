
# Income fluctuation problem with capital income risk

An agent with discount factor $\beta \in (0, 1)$ and CRRA utility $u(c) = c^{1-\gamma}/(1 - \gamma)$, with $\gamma > 1$, chooses consumption $c_t$ to maximize $\mathbb E \sum_{t \ge 0} \beta^t u(c_t)$ subject to

$$a_{t+1} = R_{t+1} (a_t - c_t) + y_{t+1}, \qquad 0 \le c_t \le a_t, \qquad a_0 \text{ given}.$$

The gross returns $R_t$ and earnings $y_t$ are independent of each other and i.i.d. over time. Earnings have a density on $[\underline y, \bar y]$ with $\underline y > 0$, and returns have a density on $[\underline R, \infty)$ with $\underline R > 0$. The standing assumptions are:

- (A1) $\beta\, \mathbb E R^{1-\gamma} < 1$;
- (A2) $\mu\, \mathbb E R < 1$, where $\mu = \bigl(\beta\, \mathbb E R^{1-\gamma}\bigr)^{1/\gamma}$;
- (A3) $\mathbb P(\beta R > 1) > 0$, and all moments of $R$ are finite;
- (A4) $\bar y^{-\gamma} < \beta\, \mathbb E[R\, y^{-\gamma}]$.

The *problem without earnings* is the same problem with $y_t = 0$. The *wealth accumulation equation* under a consumption function $c$ is $a_{t+1} = R_{t+1} (a_t - c(a_t)) + y_{t+1}$.

## Expansion

Statement prerequisites:

None: the definition is stated directly in terms of random variables and an optimization problem; it uses no other page of the graph.

Proof prerequisites:

None: this page is a definition and states no result to prove.

## Sources
- J. Benhabib, A. Bisin and S. Zhu, "The wealth distribution in Bewley economies with capital income risk", *Journal of Economic Theory* 159:489–515, 2015, <https://doi.org/10.1016/j.jet.2015.07.013> (version read: the published article, from the Internet Archive capture of 16 September 2026 of the co-author's former link, <https://shenghaozhu.weebly.com/uploads/2/3/0/5/23050810/benhabibbisinzhu2015.pdf>): Section 2, the income fluctuation problem and Assumption 1 i)–v) (p. 492), Section 3.1, the problem with no earnings (p. 494), and Section 4, (4) (p. 496).
