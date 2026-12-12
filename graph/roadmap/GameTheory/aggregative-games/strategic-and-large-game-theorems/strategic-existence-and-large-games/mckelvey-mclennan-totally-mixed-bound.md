# McKelvey-McLennan maximal number of totally mixed equilibria

McKelvey and McLennan determine exactly how many regular totally mixed Nash equilibria a finite game with given strategy counts can have: the bound is a combinatorial count of partitions, equal to a Bernstein mixed volume, and it is attained.

**Setting.** Fix $n\ge2$ players with pure-strategy sets of sizes $m_1,\dots,m_n\ge1$ and set $d_i=m_i-1$. A Nash equilibrium is totally mixed if every pure strategy has positive probability, and regular if it is regular in Harsanyi's sense. Let $P_i=\{(i,1),\dots,(i,d_i)\}$ and $P=\bigcup_iP_i$. Let $E(m_1,\dots,m_n)$ be the number of ordered partitions $(B_1,\dots,B_n)$ of $P$ with $|B_i|=d_i$ and $B_i\cap P_i=\emptyset$ for every $i$. Equivalently, writing $[x^\gamma]p$ for the coefficient of the monomial $x^\gamma$ in a polynomial $p$,

$$
E(m_1,\dots,m_n)=\Bigl[\prod_{i=1}^nx_i^{d_i}\Bigr]\prod_{i=1}^n\Bigl(\sum_{j\ne i}x_j\Bigr)^{d_i}.
$$

**Theorem (McKelvey–McLennan 1997).** Every game with strategy-set sizes $m_1,\dots,m_n$ has at most $E(m_1,\dots,m_n)$ regular totally mixed Nash equilibria, and some game with these sizes has exactly $E(m_1,\dots,m_n)$ of them.

For two players with $m_1=m_2$ the bound is $1$; for three players with two strategies each it is $2$.

## Expansion

- Totally mixed equilibria solve, in the open product of simplices, player $i$'s $d_i$ indifference equations, each multilinear in the other players' probabilities and free of player $i$'s own.
- Bernstein's theorem bounds the number of isolated solutions in the algebraic torus by the mixed volume of the Newton polytopes, which for this multihomogeneous structure equals $E$.
- Construct games whose indifference equations are products of generic linear forms with all intersection points inside the simplices, giving $E$ regular totally mixed equilibria.

## Depends on

None.

## Proof depends on

None.

## Sources

- [McKelvey, R. D., and McLennan, A. (1997). The maximal number of regular totally mixed Nash equilibria. Journal of Economic Theory 72, 411-425](https://doi.org/10.1006/jeth.1996.2214)
