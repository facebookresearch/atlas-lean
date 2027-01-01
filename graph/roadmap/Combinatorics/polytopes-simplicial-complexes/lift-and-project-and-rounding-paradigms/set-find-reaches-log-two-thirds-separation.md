# Set-find reaches a separation of order log^(−2/3) n

The first stage of the structure theorem's proof: the procedure that projects on a random direction and deletes close pairs already achieves a separation of that order.

**Setting.** Directions $u$ are drawn uniformly from the unit sphere of $\mathbb{R}^d$, the space the points live in.

**The procedure.** *Set-find* takes a [$c$-spread unit $\ell_2^2$ representation](delta-separated-sets-and-spread-representations.md) $v_1, \dots, v_n$ and parameters: a desired separation $\Delta > 0$, a desired balance $c' > 0$ and a projection gap $\sigma > 0$, the last two depending on $c$. As there, sets of points are sets of indices, so equal vectors are allowed.

*Step 1.* Project on a uniformly random line $u$ through the origin and let $m$ be the lower median of the projections $\langle v_i, u \rangle$, the one of order $\lceil n/2 \rceil$ in ascending order. Put $S_u = \{v_i : \langle v_i, u \rangle \ge m + \sigma/\sqrt{d}\}$ and $T_u = \{v_i : \langle v_i, u \rangle \le m\}$. If $\lvert S_u \rvert < 2c'n$, halt.

*Step 2.* While some $v_i \in S_u$ and $v_j \in T_u$ have $\lVert v_i - v_j \rVert^2 \le \Delta$, delete $v_i$ from $S_u$ and $v_j$ from $T_u$. Output the remaining sets.

**Definition (cover).** A set of vectors in $\mathbb{R}^d$ is an *$(\varepsilon, \delta)$-cover* when for at least a $\delta$ fraction of unit vectors $u$ there is a member $w_j$ with $\langle u, w_j \rangle \ge \varepsilon$. A point $v$ is *$(\varepsilon, \delta)$-covered* by a set $X$ when $\{x - v : x \in X\}$ is such a cover. The vectors may have any norm: differences of two unit vectors can have norm up to $2$, and with a bound of one on the norm the lemma below would fail for unscaled point sets.

**Definition (matching cover).** Let $\sigma, \delta, c' > 0$. A *$(\sigma, \delta, c')$-matching cover* of a set of points is a set $\mathcal{M}$ of matchings such that, for at least a fraction $\delta$ of directions $u$, some $M_u \in \mathcal{M}$ has at least $c'n$ pairs, each satisfying $\langle v_i - v_j, u \rangle \ge \sigma/\sqrt{d}$, the gap that step 1 gives. Its *matching graph* is the multigraph union of those matchings.

**Definition ($k$-core).** For a set of points $(\sigma, \delta, c')$-matching covered with matching graph $M$, the *$k$-core* $S_k$ consists of the points $v$ that are $(k\,\sigma/(2\sqrt{d}), 1/2)$-covered by points within $k$ hops of $v$ in $M$.

**Lemma.** Let $\sigma, \delta, c' > 0$. For every set of $n$ points $(\sigma, \delta, c')$-matching covered by $\mathcal{M}$ with matching graph $M$, there are positive constants $a = a(\delta, c')$ and $b = b(\delta, c')$ such that for every $k \ge 1$, either $\lvert S_k \rvert \ge a^k n$, or some pair $(v_i, v_j)$ at distance at most $k$ in $M$ has $\lVert v_i - v_j \rVert \ge b\sigma/\sqrt{k}$.

**Theorem.** For $0 < c < 1$ and $n \ge 2$ there are $c', \sigma > 0$, depending only on $c$, and $\Delta = \Omega(1/\log^{2/3} n)$ such that, for a $c$-spread unit $\ell_2^2$ representation, set-find outputs two $\Delta$-separated sets of at least $c'n$ points each with at least a constant positive probability.

The source states the theorem for a $c$-spread representation without restricting $c$; the spread condition is vacuous for $c \ge 1$, since its right-hand side is then not positive, so the restriction $0 < c < 1$ is a correction made here.

## Depends on

- [Spread representations and Δ-separated sets](delta-separated-sets-and-spread-representations.md)

## Proof depends on

Not broken down here.

## Expansion

The theorem follows from the lemma with Lemma 3, that if set-find passes step 1 but then fails for a constant fraction of the directions, the deleted pairs form a matching cover (one failing direction is not enough), Lemma 6, that with constant probability step 1 does not halt, and Lemma 5 for the final union bound. Lemma 6 is stated for $c < 1/3$; this loses nothing, since a $c$-spread representation is $c_0$-spread for every $0 < c_0 \le \min(c, 1 - c)$. The lemma itself rests on the uniform matching covers of Definition 5, Lemma 4, the concentration and boosting results Lemma 9 and Claim 13, and Lemmas 10 and 11. Pages for those are what this statement needs.

## Remarks

The source's claims beyond the statement above. The source credits J. R. Lee (2005) with a stronger first case of the lemma, in which $S_k$ has at least $\lvert M \rvert/2$ points, so that the second case gives a pair with $\lVert v_i - v_j \rVert \ge g\sigma$ for a constant $g$. By the source, set-find without any change then finds large sets with separation $\Omega_c(1/\sqrt{\log n})$ (Section 3.4, p. 5:15).

## Sources

- S. Arora, S. Rao and U. Vazirani, "Expander flows, geometric embeddings and graph partitioning", *Journal of the ACM* 56(2) (2009), Article 5, pp. 5:1–5:37, doi:[10.1145/1502793.1502794](https://doi.org/10.1145/1502793.1502794); the published article, open on an author's page at [berkeley.edu](https://people.eecs.berkeley.edu/~vazirani/pubs/arvjacm.pdf): Section 3, set-find, p. 5:11; Section 3.2, Definitions 4 and 6 and Lemma 3, pp. 5:12–5:13; Section 3.4, Definition 8, Lemma 7 and Theorem 8, pp. 5:14–5:15.
