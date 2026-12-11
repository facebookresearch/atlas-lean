# More balanced binary choices are more often decided by consumption utility

Let $U$, $\Delta_k$, $g$ and $\tilde U$ be as in [focus-weighted utility](focus-weighted-utility.md), and assume $g > 0$. A *binary decision with pluses $(K_p, p)$ and minuses $(K_m, m)$* is a choice set $C = \{c^1, c^2\}$ in which $c^1$ is better than $c^2$ by $p > 0$ in consumption utility on exactly $K_p \ge 1$ attributes, worse by $m > 0$ on exactly $K_m \ge 1$ attributes, and equal on all other attributes. Its total pluses and minuses are $P = K_p p$ and $M = K_m m$, and its *balance ratio* is $K_p / K_m$. Since $U(c^1) - U(c^2) = P - M$, when $P \ne M$ the consumption-utility-maximizing option is $c^1$ if $P > M$ and $c^2$ if $P < M$.

**Proposition.** Consider two binary decisions with the same $p$ and the same ratio $P/M \ne 1$, with balance ratios $R'$ and $R$ such that $R' < R \le 1$ or $R' > R \ge 1$. If in the decision with ratio $R'$ the agent is willing to choose the consumption-utility-maximizing option, then in the decision with ratio $R$ she strictly prefers the consumption-utility-maximizing option.

## Depends on

- [Focus-weighted utility](focus-weighted-utility.md)

## Proof depends on

None beyond the statement prerequisites.

- *Reduction.* The ranges are $\Delta_k = p$ on the plus attributes, $m$ on the minus attributes and $0$ elsewhere, so $\tilde U(c^1) - \tilde U(c^2) = P g(p) - M g(m)$. From $p = P/K_p$ and $m = M/K_m$, $m = \rho\, r\, p$ with $\rho = M/P$ and $r = K_p/K_m$. With $p$ and $\rho$ fixed, the decision depends on the balance ratio only through $m(r) = \rho r p$, which is strictly increasing in $r$.
- *$R' < R \le 1$, $P < M$* (the right choice is $c^2$). Willing to choose $c^2$ at $R'$ means $P g(p) \le M g(m(R'))$; since $g$ is strictly increasing, $M g(m(R)) > M g(m(R')) \ge P g(p)$, so $c^2$ is strictly preferred at $R$.
- *$R' < R \le 1$, $P > M$* (the right choice is $c^1$). $p / m(R) = (P/M)/R > 1$, so $g(p) > g(m(R)) > 0$ and $P g(p) > P g(m(R)) > M g(m(R))$: $c^1$ is strictly preferred at $R$, whatever happens at $R'$.
- *$R' > R \ge 1$, $P > M$.* Willing to choose $c^1$ at $R'$ means $P g(p) \ge M g(m(R'))$; since $m(R) < m(R')$, $M g(m(R)) < M g(m(R')) \le P g(p)$.
- *$R' > R \ge 1$, $P < M$.* $m(R) / p = (M/P) R > 1$, so $g(m(R)) > g(p) > 0$ and $M g(m(R)) > M g(p) > P g(p)$.

The page assumes $g > 0$.

## Sources

- B. Kőszegi and A. Szeidl, "A model of focusing in economic choice", *Quarterly Journal of Economics* 128(1) (2013), 53–104, <https://doi.org/10.1093/qje/qjs049>, Section III.B, the setup of two-option decisions with $K_p$ pluses of size $p$ and $K_m$ minuses of size $m$, $P = K_p p$, $M = K_m m$, and Proposition 4 (more rationality in more balanced choices), pp. 67–68; proof in Appendix D, p. 101. The source states the conclusion as "if the agent maximizes consumption utility for $K_p/K_m = R'$, then she also maximizes consumption utility for $K_p/K_m = R$"; its proof shows the strict form stated here. "Equal on all other attributes" is the page's reading of the source's two-option setup.
