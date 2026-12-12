# Worst-case norm bounds for folding lattice witnesses without norm reduction

Let $q,j,m$ be natural numbers with $q>0$, put $R_q=(\mathbb Z/q\mathbb Z)[X]/(X^{2^j}+1)$, and let
$\mathcal C$ be a finite strong sampling set in $R_q$. Write $\|w\|_\infty$ for the largest absolute
centered coefficient among the entries of a witness $w\in R_q^m$, taking it to be zero for an empty
vector. Let $B,\gamma\ge 0$ and suppose multiplication by the centered integral lift of each
challenge in $\mathcal C$ has coefficient operator norm at most $\gamma$.

A fold of two witnesses $u,v$ of norm at most $B$ has $\|u+rv\|_\infty\le (1+\gamma)B$ for every
$r\in\mathcal C$. In a binary tree with leaves of norm at most $B$, where each parent folds its
children with a challenge from $\mathcal C$, every node at level $k$ has norm at most
$(1+\gamma)^k B$, counting the leaves as level zero. If a running witness starts with norm at most
$B$ and each step folds in a fresh witness of norm at most $B$ using a challenge from $\mathcal C$,
its norm after $k$ steps is at most $(1+k\gamma)B$.

For any real threshold $\beta$, if $(1+\gamma)^k B<\beta$, every node through level $k$ has norm
strictly below $\beta$. If $(1+k\gamma)B<\beta$, every running witness through step $k$ has norm
strictly below $\beta$.

## Sources

- Dan Boneh, Binyi Chen, "LatticeFold: A Lattice-based Folding Scheme and its Applications to Succinct Proof Systems", ASIACRYPT (2025), IACR ePrint 2024/257, Section 1 (contributions); the explicit bounds are derived; the source states the growth qualitatively.
