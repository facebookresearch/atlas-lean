# Johnson's random assignment satisfies half of the weight in expectation

Let a MAX SAT instance have clauses $C_1, \dots, C_m$ and nonnegative weights $w_1, \dots, w_m$, where the literals of each clause $C_j$ use distinct variables (no literal is repeated and no variable occurs both positively and negatively), and let $l_j \ge 1$ be the number of literals of $C_j$. When every variable is set true independently with probability $1/2$, the clause $C_j$ is satisfied with probability $1 - 2^{-l_j} \ge 1/2$, so the expected weight $E[W]$ of the satisfied clauses satisfies

$$E[W] = \sum_{j=1}^m w_j \left(1 - 2^{-l_j}\right) \ge \frac12 \sum_{j=1}^m w_j \ge \frac12\, \mathrm{OPT},$$

where $\mathrm{OPT}$ is the maximum weight of a set of clauses that one assignment satisfies. If every clause has at least $k$ literals, then $E[W] \ge (1 - 2^{-k}) \sum_j w_j \ge (1 - 2^{-k})\,\mathrm{OPT}$; in particular, if every clause has exactly $3$ literals (MAX E3SAT), then $E[W] \ge \frac78 \sum_j w_j \ge \frac78\,\mathrm{OPT}$.

## Depends on

- [Weight satisfied by a truth assignment](satisfied-weight.md)
- [Expected weight of a randomized assignment](expected-weight.md)
- [Satisfaction probability of a clause](clause-sat-prob.md)

## Proof depends on

- [Johnson's random assignment](clause-sat-prob-half.md)

## Sources

- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, [electronic edition](https://www.designofapproxalgs.com/book.pdf): Section 5.1, Theorem 5.1 and its proof (pp. 106–107), and the remarks after it on instances with clauses of length at least $k$ and on MAX E3SAT, where the guarantee is $1 - (1/2)^3 = 7/8$ (p. 107). The book's standing assumptions on clauses (no literal repeated, at most one of $x_i$ and $\bar x_i$ in a clause) are the page's distinct-variables hypothesis.
