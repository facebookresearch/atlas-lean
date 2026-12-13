# Andoni–Indyk near-optimal Euclidean locality-sensitive hashing

For every approximation factor c above one, Euclidean approximate near neighbour search has a hashing-based data structure with query time d n^(1/c^2 + o(1)) and space dn + n^(1 + 1/c^2 + o(1)); the exponent 1/c^2 is optimal among data-independent locality-sensitive hash families.

**Theorem (Andoni and Indyk, 2006).** The $(c, r)$-approximate near neighbour problem in a metric space $(M, \mathrm{dist})$ is: preprocess a set $P \subseteq M$ of $n \ge 2$ points and a radius $r > 0$ so that, for a query $q \in M$, if some $p \in P$ has $\mathrm{dist}(p, q) \le r$ the structure returns a point $p' \in P$ with $\mathrm{dist}(p', q) \le cr$; if no point of $P$ lies within distance $r$ of $q$ it may return any point within distance $cr$ or report that none was found, and it never returns a point farther than $cr$. A randomized structure *succeeds with probability at least $1/2$* if for each fixed query the guarantee holds with probability at least $1/2$ over the random choices made during preprocessing. Fix $c > 1$ and work in $\ell_2^d$, counting arithmetic operations on reals at unit cost. There is a randomized data structure for the $(c, r)$-approximate near neighbour problem in $\ell_2^d$ that succeeds with probability at least $1/2$, uses space $O(dn + n^{1+\rho})$ and answers a query in time $O(d\, n^{\rho})$, where

$$
\rho = \frac{1}{c^2} + o(1),
$$

the $o(1)$ term depending only on $c$ and tending to $0$ as $n \to \infty$, uniformly in $d$.

*Optimality is relative to the hashing model.* A family $\mathcal{H}$ of functions is $(r, cr, p, q)$-sensitive if pairs at distance at most $r$ collide under a random $h \in \mathcal{H}$ with probability at least $p$ and pairs at distance at least $cr$ with probability at most $q$; structures built from such families achieve exponent $\rho = \ln(1/p)/\ln(1/q)$. O'Donnell, Wu and Zhou (Theorem 3.1) proved: for every $d$, $c > 1$ and $0 < q < 1$ with $d / \ln(2/q) \ge 2$ there is a radius $\tau d$, with $0 < \tau < 1$ chosen depending on $d$, $c$ and $q$, such that every $(\tau d, c \tau d, p, q)$-sensitive family on the Hamming cube $\{0,1\}^d$ satisfies $\rho \ge 1/c - K\bigl[\tfrac{\ln(2/q)}{d}\,\ln\tfrac{d}{\ln(2/q)}\bigr]^{1/3}$ for a universal constant $K$ (the theorem's $\tilde O$ term). This is $1/c - o(1)$ when $\ln(1/q) = o(d)$, that is $q \ge 2^{-o(d)}$; the logarithmic factor is part of the error term and cannot be dropped. The bound is for that radius, not for every radius: for even $d$, Hamming radius $r = d/2$ and $c = 2$, the family that hashes by a uniformly random coordinate, except that with probability $1/d$ it is constant, has near-collision probability at least $1/2 + 1/(2d)$, and the only far pairs are antipodal and collide with probability $q = 1/d \ge 2^{-o(d)}$, so its $\rho$ tends to $0$. Since the Euclidean distance between points of $\{0,1\}^d$ is the square root of their Hamming distance, apply Theorem 3.1 with approximation factor $c^2$ to obtain its radius $\tau d$: a Euclidean family that is $(\sqrt{\tau d}, c\sqrt{\tau d}, p, q)$-sensitive restricts to a Hamming $(\tau d, c^2 \tau d, p, q)$-sensitive family, so it satisfies $\rho \ge 1/c^2 - K\bigl[\tfrac{\ln(2/q)}{d}\,\ln\tfrac{d}{\ln(2/q)}\bigr]^{1/3}$ (Corollary 3.2), which is $1/c^2 - o(1)$ for $\ln(1/q) = o(d)$; the optimality of the exponent $1/c^2$ is in this sense. This is a lower bound for data-independent hashing only, not for every randomized data structure; data-dependent hashing achieves smaller exponents.

## Expansion

Hash family: project the points by a random Gaussian map to $\mathbb{R}^t$ with $t$ growing slowly with $n$ (of order $\log^{2/3} n$), and partition $\mathbb{R}^t$ by *ball carving*: lay down a sequence of randomly shifted grids of balls of radius $w$, and let the hash value of a point be the first ball, in this sequence, that contains its projection (enough grids are used that every point is covered with high probability). Two points whose projections are at distance $\Delta \le 2w$ collide with probability equal to the ratio of the volume of the intersection of two radius-$w$ balls at distance $\Delta$ to the volume of their union. This ratio is, up to factors polynomial in $t$, equal to $(1 - (\Delta/2w)^2)^{t/2}$, so for projected distances $\Delta_1 \approx r$ and $\Delta_2 \approx cr$ with $r \ll w$ the exponent $\ln(1/p_1)/\ln(1/p_2)$ tends to $1/c^2$ as $t \to \infty$. The proof must control two error sources: the Gaussian projection preserves each relevant distance up to a factor $1 \pm o(1)$ only with high probability (concentration of the projected squared norm, a scaled chi-squared variable), and the polynomial-in-$t$ volume factors must be negligible against $\ln(1/p_2)$, which dictates the choice $t = \Theta(\log^{2/3} n)$ and evaluation cost $2^{O(t \log t)} = n^{o(1)}$ per hash.

Amplification (Indyk–Motwani): concatenate $K$ independent hash functions with $p_2^K \approx 1/n$, and use $L = O(n^{\rho})$ independent tables. A query inspects the buckets of its $L$ keys, stopping after $O(L)$ far points; with constant probability some table puts the near point with the query, and the expected number of far points inspected is $O(L)$, which by Markov's inequality yields success probability at least $1/2$ after a constant-factor adjustment. Space is $O(nL)$ words for the tables plus $O(dn)$ for the points.

Key unstated prerequisites needed before this node is ready for formalization:

- Locality-sensitive hash families and the Indyk–Motwani amplification by concatenation and repetition
- Concentration of Gaussian random projections of a fixed vector
- Volumes of intersections of two equal balls in high dimension, and ball-carving partitions by shifted grids of balls
- Lower bounds for locality-sensitive hashing in the regime where the far-collision probability is not tiny

## Depends on

- [Approximate near-neighbour problem](approximate-near-neighbor-problem.md)
- [LSH exponent bound rho at most 1/c for linear collision profiles](lsh-exponent-bound.md)
- [Approximate near neighbours in l2 and l1 by p-stable LSH](l2-and-l1-near-neighbors-by-p-stable-lsh.md)

## Proof depends on

- [Approximate near-neighbour problem](approximate-near-neighbor-problem.md)
- [LSH exponent bound rho at most 1/c for linear collision profiles](lsh-exponent-bound.md)
- [Approximate near neighbours in l2 and l1 by p-stable LSH](l2-and-l1-near-neighbors-by-p-stable-lsh.md)

## Sources

- A. Andoni and P. Indyk, "Near-optimal hashing algorithms for approximate nearest neighbor in high dimensions", *Proceedings of the 47th IEEE Symposium on Foundations of Computer Science* (FOCS 2006), 459–468, [https://doi.org/10.1109/FOCS.2006.49](https://doi.org/10.1109/FOCS.2006.49) (main theorem, stated in the abstract).
- A. Andoni and P. Indyk, "Near-optimal hashing algorithms for approximate nearest neighbor in high dimensions", *Communications of the ACM* 51(1) (2008), 117–122, [https://doi.org/10.1145/1327452.1327494](https://doi.org/10.1145/1327452.1327494) (survey exposition of the ball-carving construction).
- R. O'Donnell, Y. Wu and Y. Zhou, "Optimal lower bounds for locality-sensitive hashing (except when q is tiny)", *ACM Transactions on Computation Theory* 6(1) (2014), article 5, 1–13, [https://doi.org/10.1145/2578221](https://doi.org/10.1145/2578221) (Theorem 3.1: the lower bound $\rho \ge 1/c - \tilde O((\ln(2/q)/d)^{1/3})$, whose error term is $K\bigl[\tfrac{\ln(2/q)}{d}\,\ln\tfrac{d}{\ln(2/q)}\bigr]^{1/3}$ with $K$ universal, for $d/\ln(2/q) \ge 2$ and Hamming-space LSH families at a radius $\tau d$ chosen depending on $d$, $c$ and $q$; Corollary 3.2: the transfer to $\ell_s$ with $1/c^s$).
- R. O'Donnell, Y. Wu and Y. Zhou, "Optimal lower bounds for locality sensitive hashing (except when q is tiny)", arXiv version of the article above, [https://arxiv.org/abs/0912.0250](https://arxiv.org/abs/0912.0250) (Theorem 3.1 and Corollary 3.2).
