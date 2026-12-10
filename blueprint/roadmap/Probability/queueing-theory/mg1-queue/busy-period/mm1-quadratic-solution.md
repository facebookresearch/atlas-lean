# Busy-period transform with exponential service

In the first-come, first-served M/M/1 queue, arrivals are Poisson of rate $\lambda$ and one work-conserving server has independent exponential service times of rate $\mu$, independent of arrivals. Assume $0<\lambda<\mu$. Let $P$ be the time from one arrival to an empty system until the system empties again. For real $s\ge 0$, its Laplace–Stieltjes transform is

$$
\widetilde P(s)=E[e^{-sP}]=\frac{s+\lambda+\mu-\sqrt{(s+\lambda+\mu)^2-4\lambda\mu}}{2\lambda}.
$$

## Choosing the root

Substituting the exponential service transform $\widetilde B(u)=\mu/(\mu+u)$ into the busy-period equation gives $\lambda x^2-(s+\lambda+\mu)x+\mu=0$. The busy period includes the strictly positive first service, so its transform must tend to $0$ as $s\to\infty$. The plus root grows without bound. The minus root, equivalently $2\mu/(s+\lambda+\mu+\sqrt{(s+\lambda+\mu)^2-4\lambda\mu})$, has the required limit and equals $1$ at $s=0$.

## Depends on

- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Kendall–Takács equation for the busy-period transform](kendall-takacs-equation.md)

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf), March 26, 2015, §7.9, Example 7.9.1, p. 74 (exponential service transform, quadratic and bounded root); see also §4.6.2, pp. 38–39.
