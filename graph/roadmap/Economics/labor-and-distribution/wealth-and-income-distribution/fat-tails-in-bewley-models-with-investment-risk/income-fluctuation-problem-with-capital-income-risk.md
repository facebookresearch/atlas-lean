
# Income fluctuation problem with capital income risk

An agent with discount factor $\beta \in (0, 1)$ and CRRA utility $u(c) = c^{1-\gamma}/(1 - \gamma)$, with $\gamma > 1$, chooses consumption $c_t$ to maximize $\mathbb E \sum_{t \ge 0} \beta^t u(c_t)$ subject to

$$a_{t+1} = R_{t+1} (a_t - c_t) + y_{t+1}, \qquad 0 \le c_t \le a_t, \qquad a_0 \text{ given}.$$

On the underlying probability space, consumption and wealth at date $t$ are measurable with respect to the returns and earnings through $t$, and almost-everywhere measurable on the ambient space. The initial condition and all budget constraints hold almost surely. The utility formula applies for $c>0$; at $c=0$ utility is $-\infty$. The objective is the negative expected sum of discounted nonnegative costs; it may equal $-\infty$. Optimality means feasibility and attaining the maximum over feasible consumption plans, not that an optimizer exists.

The gross returns $R_t$ and earnings $y_t$ are independent of each other and i.i.d. over time. Both laws have Lebesgue densities. Earnings have support $[\underline y,\bar y]$ with $\underline y>0$; returns have support $[\underline R,\infty)$, with $\underline R>0$. The standing assumptions are:

- (A1) $\beta\, \mathbb E R^{1-\gamma} < 1$;
- (A2) $\mu\, \mathbb E R < 1$, where $\mu = \bigl(\beta\, \mathbb E R^{1-\gamma}\bigr)^{1/\gamma}$;
- (A3) $\mathbb P(\beta R > 1) > 0$, and all moments of $R$ are finite;
- (A4) $\bar y^{-\gamma} < \beta\, \mathbb E[R\, y^{-\gamma}]$.

The expectations in (A1) and (A4) use integrable $R^{1-\gamma}$ and $R y^{-\gamma}$, respectively.

The problem without earnings sets $y_t=0$ in feasibility and the wealth recursion; it retains the return assumptions but requires no earnings density, positive earnings bound or (A4). The *wealth accumulation equation* under a consumption function $c$ is $a_{t+1} = R_{t+1} (a_t - c(a_t)) + y_{t+1}$.

## Sources
- J. Benhabib, A. Bisin and S. Zhu, "The wealth distribution in Bewley economies with capital income risk", *Journal of Economic Theory* 159:489–515, 2015, <https://doi.org/10.1016/j.jet.2015.07.013> (version read: the published article, from the Internet Archive capture of 16 September 2026 of the co-author's former link, <https://shenghaozhu.weebly.com/uploads/2/3/0/5/23050810/benhabibbisinzhu2015.pdf>): Section 2, the income fluctuation problem and Assumption 1 i)–v) (p. 492), Section 3.1, the problem with no earnings (p. 494), and Section 4, (4) (p. 496).
