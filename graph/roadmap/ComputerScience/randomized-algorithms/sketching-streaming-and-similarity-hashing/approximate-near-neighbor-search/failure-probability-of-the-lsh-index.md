# Failure probability of the LSH index

Let $r>0$, $c>1$, $P_1,P_2\in[0,1]$, and let $L,T$ be positive integers; use one fixed order within tables. Consider an LSH index on a finite set $P$ with $L \ge 1$ tables, table hashes $g_1, \dots, g_L$ drawn at random, and a cutoff $T > 0$: a query $q$ lists the points $p \in P$ with $g_j(p) = g_j(q)$ table by table, looks at no more than the first $T$ of them, and answers with the first one within distance $cr$ of $q$, or with nothing. Assume that the $L$ table hashes are independent, that every collision event $\{g_j(p) = g_j(q)\}$ is measurable, and that for every table $j$ and all points $p, q$ the probability of $g_j(p) = g_j(q)$ is at least $P_1$ when $\mathrm{dist}(p, q) \le r$ and at most $P_2$ when $\mathrm{dist}(p, q) > cr$. Then every answer returned is within distance $cr$ of the query, and for every query $q$ with a point of $P$ within distance $r$,

$$
\Pr[\text{failure}] \le (1 - P_1)^L + \frac{L\, |P|\, P_2}{T}.
$$

Now take $p_1,p_2\in[0,1]$ and an integer $k\ge0$, and let each table hash be the [AND-construction](../locality-sensitive-hashing/and-hash.md) of $k$ functions of a family $\mathcal H$, with the $kL$ seeds independent, within each table as well as across tables, and each drawn from one law under which $\mathcal H$ is $(r, cr, p_1, p_2)$-sensitive. Then $P_1 = p_1^k$ and $P_2 = p_2^k$ satisfy the assumptions, and the bound reads $(1 - p_1^k)^L + L |P| p_2^k / T$. If moreover $p_1, p_2 \in (0, 1)$, $P$ is nonempty and $k = \lceil \log_{1/p_2} |P| \rceil$, $L = \lceil |P|^\rho / p_1 \rceil$ with $\rho = \ln(1/p_1)/\ln(1/p_2)$, and $T = 3L$, the failure probability is at most $e^{-1} + 1/3$.

## Proof sketch

A failure means either the near point collides with $q$ in no table, which by independence of the tables has probability at most $(1 - P_1)^L$, or the first $T$ candidates are all far. The expected number of far candidates over $L$ tables is at most $L |P| P_2$, so by Markov's inequality there are at least $T$ of them with probability at most $L|P|P_2 / T$. Under the AND-construction, a collision in table $j$ means a collision of all $k$ component functions, which are independent, so its probability is a product of $k$ factors, each at least $p_1$ for a near pair and at most $p_2$ for a far pair. With $k = \lceil \log_{1/p_2} |P| \rceil$ we have $|P| p_2^k \le 1$ and $p_1^k \ge p_1 |P|^{-\rho}$, so $L p_1^k \ge 1$ and $(1 - p_1^k)^L \le e^{-1}$, while $L |P| p_2^k / (3L) \le 1/3$.

## Depends on

- [Locality-sensitive hashing index with L tables and a stopping rule](lsh-index.md)
- [Approximate near-neighbour problem](approximate-near-neighbor-problem.md)
- [Locality-sensitive hash families](../locality-sensitive-hashing/locality-sensitive-hash-families.md)
- [AND-construction](../locality-sensitive-hashing/and-hash.md)

## Proof depends on

- [Amplification of locality-sensitive families by banding](../locality-sensitive-hashing/amplification-of-locality-sensitive-families-by.md)

## Sources

- P. Indyk and R. Motwani, "Approximate Nearest Neighbors: Towards Removing the Curse of Dimensionality", Proceedings of the 30th ACM Symposium on Theory of Computing (STOC), 1998.
- S. Har-Peled, P. Indyk and R. Motwani, "Approximate Nearest Neighbor: Towards Removing the Curse of Dimensionality", Theory of Computing 8(14), 2012, §3.2, pp. 337–338: the choice of $g_1, \dots, g_L$ independently and uniformly at random, each a tuple of $k$ functions of $\mathcal H$, the events $E_1$ and $E_2$ (p. 337), and Theorem 3.4 with its proof (p. 338), which assumes $p_1, p_2 \in (0, 1)$, takes $k = \lceil \log_{1/p_2} n \rceil$, $L = n^\rho / p_1$ and $T = 3L$, and bounds the failure probability by $1/3 + 1/e$.
