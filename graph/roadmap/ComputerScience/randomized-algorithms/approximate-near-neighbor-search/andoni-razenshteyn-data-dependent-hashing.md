# Andoni–Razenshteyn optimal data-dependent hashing

Data-dependent hashing solves Euclidean approximate near neighbour search with exponent 1/(2c^2 - 1) and Hamming search with exponent 1/(2c - 1), below the lower bounds that hold for data-independent locality-sensitive hash families.

**Theorem (Andoni and Razenshteyn, 2015).** The $(c, r)$-approximate near neighbour problem in a metric space $(M, \mathrm{dist})$ is: preprocess a set $P \subseteq M$ of $n \ge 2$ points and a radius $r > 0$ so that, for a query $q \in M$, if some $p \in P$ has $\mathrm{dist}(p, q) \le r$ the structure returns a point $p' \in P$ with $\mathrm{dist}(p', q) \le cr$; if no point of $P$ lies within distance $r$ of $q$ it may return any point within distance $cr$ or report that none was found, and it never returns a point farther than $cr$. A randomized structure *succeeds with probability at least $1/2$* if for each fixed query the guarantee holds with probability at least $1/2$ over the random choices made during preprocessing. Fix $c > 1$ and count arithmetic operations on reals at unit cost. For the $(c, r)$-approximate near neighbour problem in $\ell_2^d$ there is a randomized data structure that succeeds with probability at least $1/2$, uses space $O(n^{1+\rho+o(1)} + dn)$ and answers a query in time $O(d\, n^{\rho + o(1)})$, where

$$
\rho = \frac{1}{2c^2 - 1},
$$

and the $o(1)$ terms depend only on $c$ and tend to $0$ as $n \to \infty$. For the Hamming cube $\{0,1\}^d$ the same holds with $\rho = 1/(2c - 1)$. This follows from the Euclidean case: for $x, y \in \{0,1\}^d$ the Euclidean distance is the square root of the Hamming distance, so Hamming radii $r$ and $cr$ become Euclidean radii $\sqrt{r}$ and $\sqrt{c}\sqrt{r}$, and $1/(2(\sqrt{c})^2 - 1) = 1/(2c - 1)$.

Since $2c^2 - 1 > c^2$ and $2c - 1 > c$ for $c > 1$, both exponents are strictly smaller than the lower bounds $1/c^2 - o(1)$ (Euclidean) and $1/c - o(1)$ (Hamming) of O'Donnell, Wu and Zhou for hash families chosen independently of the data. Those lower bounds hold at the radius chosen in their Theorem 3.1 and Corollary 3.2, in the regime $\ln(1/q) = o(d)$ (that is, $q \ge 2^{-o(d)}$), and not at every radius; the precise statement and a counterexample at Hamming radius $d/2$ are on the page [Andoni–Indyk near-optimal Euclidean locality-sensitive hashing](andoni-indyk-near-optimal-euclidean-lsh.md). The comparison is with that model at those radii only: the improvement comes from letting the hash functions depend on the data set.

## Expansion

Spherical LSH: on a sphere of radius $R$, hash a point by which of many random spherical caps of a fixed angular size it falls in first. If the data points are *pseudo-random*, meaning no cap of the sphere of angular radius noticeably smaller than $\pi/2$ contains a non-negligible fraction of them, then typical far pairs are nearly orthogonal, at distance about $\sqrt{2} R$, and the collision probabilities of near pairs (distance at most $\sqrt{2}R/c$ after normalization) and far pairs give exponent $1/(2c^2 - 1) + o(1)$.

Arbitrary data are reduced to this case recursively through three mutually recursive procedures (Section 5 of the author version). *Process* handles the general case: it removes clusters of radius $2c^2$ around data points and partitions the rest with a data-independent ball-carving family, producing instances that lie in balls. *ProcessBall* handles data inside a ball $B(o, R)$. It rounds all distances to $o$ up to multiples of a small $\delta$, which changes pairwise distances by at most $2\delta$, and splits the ball into thin annuli. For each pair of a data radius $\delta i$ and a query radius $\delta j$ that is not trivially infeasible, it builds a *ProcessSphere* structure on the sphere $\partial B(o, \delta i)$, with thresholds adjusted by projecting the query onto that sphere. *ProcessSphere* handles points and queries on a sphere $\partial B(o, R)$. Unless a base case applies, it repeatedly extracts *dense caps*: balls of radius $(\sqrt{2} - \varepsilon) R$ **centred at a point of the sphere** $\partial B(o, R)$ containing at least a $\tau$ fraction of the current points. Its pseudo-random remainder, which contains no such cap, is partitioned with spherical LSH, recursing on each part.

The progress invariant is the following. A cap of radius $(\sqrt{2} - \varepsilon)R$ centred on the sphere is enclosed in a ball with unconstrained centre of radius at most $(1 - \Omega(\varepsilon^2)) R$ (Claim 5.1 and Figure 1). The dense cluster is passed to *ProcessBall* with this strictly smaller radius, and the annulus decomposition then deals with its points not lying on the new sphere. Restricting cap centres to the sphere is essential. A ball of radius $(\sqrt{2} - \varepsilon)R$ with an arbitrary centre, for example the centre $o$ itself, can contain all points, including antipodal pairs at distance $2R$, and then admits no enclosing ball of radius below $R$. Queries follow every dense-cap child and the single LSH part containing them, and *ProcessBall* queries the relevant annulus structures. Radii shrink by a factor $1 - \Omega(\varepsilon^2)$ along dense-cap branches until a base case applies (for instance $r_2 \ge \sqrt{2} R$, where spherical LSH applies directly, or $r_1 / r_2 \le 1/(2c^2 - 1)$). The analysis bounds the number of *ProcessBall* calls along any recursion path and the expected length of runs of the other calls (Claims 5.3 and following), and lets $\varepsilon, \tau \to 0$ slowly with $n$. This gives total space and query exponents $\rho + o(1)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Spherical locality-sensitive hashing and its collision probabilities for near and nearly orthogonal pairs
- Pseudo-random point sets, dense caps centred on the sphere and their smaller enclosing balls (Claim 5.1), and the annulus discretization of a ball
- Bounded-depth recursive data structures and the accounting of space and query exponents
- The square-root embedding of Hamming space into Euclidean space, and LSH lower bounds for data-independent families

## Depends on

- [Approximate near-neighbour problem](approximate-near-neighbor-problem.md)
- [LSH exponent bound rho at most 1/c for linear collision profiles](lsh-exponent-bound.md)
- [Locality-sensitive hash families](../locality-sensitive-hashing/locality-sensitive-hash-families.md)

## Proof depends on

- [Approximate near-neighbour problem](approximate-near-neighbor-problem.md)
- [LSH exponent bound rho at most 1/c for linear collision profiles](lsh-exponent-bound.md)
- [Locality-sensitive hash families](../locality-sensitive-hashing/locality-sensitive-hash-families.md)

## Sources

- A. Andoni and I. Razenshteyn, "Optimal data-dependent hashing for approximate near neighbors", *Proceedings of the 47th ACM Symposium on Theory of Computing* (STOC 2015), 793–801, [https://doi.org/10.1145/2746539.2746553](https://doi.org/10.1145/2746539.2746553) (main theorem, stated in the abstract); author version arXiv:1501.01062, [https://arxiv.org/abs/1501.01062](https://arxiv.org/abs/1501.01062) (Section 4.1 and Figure 1 for the dense-cap decomposition, Section 5 for the procedures *Process*, *ProcessBall* and *ProcessSphere*, and Claims 5.1–5.3).
- R. O'Donnell, Y. Wu and Y. Zhou, "Optimal lower bounds for locality-sensitive hashing (except when q is tiny)", *ACM Transactions on Computation Theory* 6(1) (2014), article 5, 1–13, [https://doi.org/10.1145/2578221](https://doi.org/10.1145/2578221) (Theorem 3.1: the lower bound $\rho \ge 1/c - \tilde O((\ln(2/q)/d)^{1/3})$, whose error term is $K\bigl[\tfrac{\ln(2/q)}{d}\,\ln\tfrac{d}{\ln(2/q)}\bigr]^{1/3}$ with $K$ universal, for $d/\ln(2/q) \ge 2$ and Hamming-space LSH families at a radius $\tau d$ chosen depending on $d$, $c$ and $q$; Corollary 3.2: the transfer to $\ell_s$ with $1/c^s$).
- R. O'Donnell, Y. Wu and Y. Zhou, "Optimal lower bounds for locality sensitive hashing (except when q is tiny)", arXiv version of the article above, [https://arxiv.org/abs/0912.0250](https://arxiv.org/abs/0912.0250) (Theorem 3.1 and Corollary 3.2).
