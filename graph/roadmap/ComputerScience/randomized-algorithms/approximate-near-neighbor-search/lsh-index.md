# Locality-sensitive hashing index with L tables and a stopping rule

Let $X$ be a metric space with distance $\mathrm{dist}$, let $P \subseteq X$ be a finite set of $n = |P|$ points (possibly empty), let $r$ and $c$ be real numbers, let $(h_\omega)_{\omega \in \Omega}$ be a family of hash functions $h_\omega : X \to Y$ indexed by seeds $\omega$ in a set $\Omega$, whose values in $Y$ can be compared for equality, and let $p_1$ and $p_2$ be real numbers, the collision probabilities on near and far pairs. Take

$$
\rho = \frac{\ln(1/p_1)}{\ln(1/p_2)}, \quad k = \left\lceil \log_{1/p_2} n \right\rceil, \quad L = \left\lceil n^\rho / p_1 \right\rceil, \quad T = 3L,
$$

where $\log_{1/p_2} n = \ln n / \ln(1/p_2)$, a ceiling is read as $0$ when its argument is negative, and the conventions $\ln x = \ln |x|$ (so $\ln 0 = 0$), $1/0 = 0$ and $x/0 = 0$ apply. Thus $\rho = 0$ when $p_1 = 0$, $p_2 = 0$ or $p_2 = 1$; $k = 0$ when $p_2 = 0$ or $p_2 = 1$; and $L = 0$ when $p_1 = 0$.

The *LSH index with the standard parameters* gives each of the $L$ tables $k$ seeds $\omega_{j,1}, \dots, \omega_{j,k}$. Table $j$ hashes a point $x$ to the tuple $g_j(x) = (h_{\omega_{j,1}}(x), \dots, h_{\omega_{j,k}}(x))$, the [AND-construction](../locality-sensitive-hashing/and-hash.md) of the family with the seeds of table $j$. For a query $q \in X$, the candidates are the points $p \in P$ with $g_j(p) = g_j(q)$, listed table by table for $j = 1, \dots, L$ and, within each table, in one fixed order of $P$, so that a point appears once for each table in which it collides with $q$. The query looks at no more than the first $T = 3L$ candidates and answers with the first of them within distance $cr$ of $q$, that is with $\mathrm{dist}(q, p) \le c r$, or with nothing if there is none. When $P$ is empty, or when $p_1 = 0$ so that there are no tables, the answer is nothing; when $k = 0$, every point of $P$ is a candidate in every table.

## Remarks

The source's claims beyond the statement above. Har-Peled, Indyk and Motwani (§3.2, p. 337) use the index to solve the [Approximate near-neighbour problem](approximate-near-neighbor-problem.md). They build it from an $(r, cr, p_1, p_2)$-sensitive family $\mathcal H$ (Definition 3.3, p. 337: a pair at distance at most $r$ collides with probability at least $p_1$, and a pair at distance more than $cr$ with probability at most $p_2$; [Locality-sensitive hash families](../locality-sensitive-hashing/locality-sensitive-hash-families.md) states this notion with the far condition at distance at least $cr$), and they choose the $L$ tuple hashes $g_1, \dots, g_L$ independently and uniformly at random, each a tuple of $k$ functions of $\mathcal H$ (§3.2, p. 337). This is the scheme of independently drawn bands of [Amplification of locality-sensitive families by banding](../locality-sensitive-hashing/amplification-of-locality-sensitive-families-by.md), with $L$ bands of $k$ rows. The query stops after the first $3L$ points, duplicates included, and returns any examined point within distance $cr$ of $q$ (§3.2, p. 337). Theorem 3.4 (p. 338) assumes $p_1, p_2 \in (0, 1)$, and its proof takes $k = \lceil \log_{1/p_2} n \rceil$ and $L = n^\rho / p_1$, with no ceiling on $L$. In that proof, a tuple hash makes a pair at distance at most $r$ collide with probability at least $p_1^k$, and a pair at distance more than $cr$ with probability at most $p_2^k$; for $k > 0$ this is the single-band case of the banding page above.

## Sources

- P. Indyk and R. Motwani, "Approximate Nearest Neighbors: Towards Removing the Curse of Dimensionality", Proceedings of the 30th ACM Symposium on Theory of Computing (STOC), 1998.
- S. Har-Peled, P. Indyk and R. Motwani, "Approximate Nearest Neighbor: Towards Removing the Curse of Dimensionality", Theory of Computing 8(14), 2012, §3.2, pp. 337–338: Definition 3.3, the index, and Theorem 3.4 with its proof.
