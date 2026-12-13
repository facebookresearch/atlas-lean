# Time-reversal symmetrization of a Markov chain

Let $P$ be a real row-stochastic matrix on a finite state space $I$, and let $\pi$ be a probability row vector with $\pi_i > 0$ for every $i$ and $\pi P = \pi$. Write $D = \operatorname{diag}(\pi)$ and $B(x, y) = x^\top D y$, and let the **backward** (time-reversed) matrix be $R_{ij} = \pi_j P_{ji} / \pi_i$.

1. $R = D^{-1} P^\top D$.
2. If $X$ and $Y$ map a measure space with measure $\mu$ into $I$, with measurable fibres and $\mu(X = a, Y = b) = \pi_a P_{ab}$ for all $a, b$, then $\mu(X = j \mid Y = i) = R_{ij}$ for all $i, j$: $R$ is the law of the earlier state given the later one.
3. $R$ is row-stochastic and $\pi R = \pi$.
4. For a real matrix $A$ on $I$, $B(Ax, y) = B(x, Py)$ for all real vectors $x, y$ if and only if $A = R$: $R$ is the adjoint of $P$ for $B$.
5. $R = P$ if and only if $P$ satisfies detailed balance, $\pi_i P_{ij} = \pi_j P_{ji}$ for all $i, j$.
6. For $\alpha, \beta \ge 0$ with $\alpha + \beta > 0$, the mixture $(\alpha P + \beta R)/(\alpha + \beta)$ is row-stochastic and has $\pi$ as a stationary vector.
7. The **symmetrized** matrix $S = \tfrac12 (P + R)$ satisfies detailed balance, $\pi_i S_{ij} = \pi_j S_{ji}$ for all $i, j$, and is self-adjoint for $B$: $B(Sx, y) = B(x, Sy)$ for all $x, y$.

## Sources

- J. Keck, C. Barry, C. F. Doeller and J. Jost, *Impact of symmetry in local learning rules on predictive neural representations and generalization in spatial navigation*, PLoS Computational Biology 21 (2025), e1013056, §4.2, Eqs. (39)–(48), and §2.4, Eq. (19). <https://doi.org/10.1371/journal.pcbi.1013056> (PMCID: PMC12184951)
- The source states these for a finite chain sampled in its stationary distribution, and gives the mixture in Eq. (19); that the mixture is row-stochastic with $\pi$ stationary is derived here. The entries of $R$ follow the source's Eq. (43); its Eq. (42) prints the reciprocal weight ratio.
