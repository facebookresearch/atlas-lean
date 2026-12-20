# Kemp-Long order of extraction of multiple deposits

When several deposits of a perfectly substitutable resource have constant unit costs, efficient and competitive extraction exhaust them in order of increasing cost; the ordering can fail once deposits serve different uses.

**Setting.** Deposits $i=1,\dots,m$ have stocks $S_i>0$ and constant unit costs $c_1<c_2<\dots<c_m$. Aggregate extraction is $Q_t=\sum_iq_{it}$ with $q_{it}\ge0$ and $\int_0^\infty q_{it}\,dt\le S_i$. The planner maximizes

$$
\int_0^\infty e^{-rt}\left[U(Q_t)-\sum_{i=1}^{m}c_iq_{it}\right]dt,
$$

with $r>0$ and $U$ strictly increasing, strictly concave and $C^{1}$ with $U'(0^{+})>c_m$.

**Theorem (Herfindahl 1967; Kemp and Long 1980).** In any optimal program there are times $0\le T_1\le\dots\le T_m$ such that, up to null sets, only deposit $i$ is extracted on $[T_{i-1},T_i)$ (with $T_0=0$) and deposit $i$ is exhausted at $T_i$. The competitive equilibrium with price-taking owners yields the same program. When deposits supply different sectors, so they are not perfect substitutes in use, least-cost-first ordering need not hold.

## Expansion

- Each deposit's net price satisfies $p_t-c_i=\lambda_ie^{rt}$ while it is in use, with $p_t=U'(Q_t)$.
- Two deposits with different costs cannot both satisfy this rule on an interval of positive length, ruling out simultaneous extraction.
- Comparing net-price growth shows the cheaper deposit must be used first.
- Equivalence with competition follows from the owners' arbitrage conditions; a two-sector example shows failure of ordering.

## Depends on

- [Exhaustible resource extraction program](exhaustible-resource-extraction-program.md)

## Proof depends on

None.

## Sources

- [Kemp and Long (1980), On Two Folk Theorems Concerning the Extraction of Exhaustible Resources, Econometrica 48, 663](https://doi.org/10.2307/1913129)
- Herfindahl (1967), Depletion and economic theory, in Gaffney (ed.), Extractive Resources and Taxation, University of Wisconsin Press.
- [Review record of Gaffney (ed.), Extractive Resources and Taxation, Canadian Journal of Economics 2 (1969), 145](https://doi.org/10.2307/133583)
