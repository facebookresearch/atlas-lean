# Lotteries inducing an ex ante stable random matching are over stable matchings

In a school-choice problem, let $\rho$ be an ex ante stable random matching and $\lambda$ a lottery over matchings that induces it, $\rho^\lambda = \rho$. Then every matching in the support of $\lambda$ is stable.

Combined with the existence of a lottery inducing any given random matching, which the source states as its school-choice form of the Birkhoff–von Neumann theorem, this gives that an ex ante stable random matching is ex post stable; that consequence is not stated here.

## Depends on

- [School-choice problem](problem.md)
- [Random matching](is-random-matching.md)
- [Ex ante stability](is-ex-ante-stable.md)
- [Matching](is-matching.md)
- [Lottery over matchings](is-lottery.md)
- [Matrix induced by weights on assignments](induced.md)
- [Stable matching](is-stable.md)

## Proof depends on

None beyond the statement prerequisites: an unstable matching $\mu$ in the support has a pair $i, j$ with $\mu_j \mathrel{P_i} \mu_i$ and $i \succ_{\mu_j} j$, and $\lambda_\mu > 0$ gives $\rho_{j,\mu_j} > 0$ and $\rho_{i,\mu_i} > 0$, which is ex ante justified envy.

## Sources

- Onur Kesten and M. Utku Ünver, "A theory of school-choice lotteries", Theoretical Economics 10 (2015), 543–595, Proposition 1 (second part) and its proof (Section 4.2). <https://doi.org/10.3982/TE1558>
