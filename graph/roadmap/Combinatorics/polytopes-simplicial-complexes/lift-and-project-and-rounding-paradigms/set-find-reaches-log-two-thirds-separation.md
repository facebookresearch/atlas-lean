# Set-find reaches a separation of order log^(−2/3) n

The first stage of the structure theorem's proof: the procedure that projects on a random direction and deletes close pairs already achieves a separation of that order.

**Setting.** Directions $u$ are drawn uniformly from the unit sphere of $\mathbb{R}^d$, the space the points live in.

**The procedure.** *Set-find* takes a [$c$-spread unit $\ell_2^2$ representation](delta-separated-sets-and-spread-representations.md) $v_1, \dots, v_n$ and parameters: a desired separation $\Delta$, a desired balance $c'$ and a projection gap $\sigma$, the last two depending on $c$.

*Step 1.* Project on a uniformly random line $u$ through the origin and let $m$ be the largest value with $\langle v, u \rangle \ge m$ for half the points. Put $S_u = \{v_i : \langle v_i, u \rangle \ge m + \sigma/\sqrt{d}\}$ and $T_u = \{v_i : \langle v_i, u \rangle \le m\}$. If $\lvert S_u \rvert < 2c'n$, halt.

*Step 2.* While some $v_i \in S_u$ and $v_j \in T_u$ have $\lVert v_i - v_j \rVert^2 \le \Delta$, delete $v_i$ from $S_u$ and $v_j$ from $T_u$. Output the remaining sets.

**Definition (cover).** A set of vectors in $\mathbb{R}^d$, each of norm at most one, is an *$(\varepsilon, \delta)$-cover* when for at least a $\delta$ fraction of unit vectors $u$ there is a member $w_j$ with $\langle u, w_j \rangle \ge \varepsilon$. A point $v$ is *$(\varepsilon, \delta)$-covered* by a set $X$ when $\{x - v : x \in X\}$ is such a cover.

**Definition (matching cover).** A *$(\sigma, \delta, c')$-matching cover* of a set of points is a set $\mathcal{M}$ of matchings such that, for at least a fraction $\delta$ of directions $u$, some $M_u \in \mathcal{M}$ has at least $c'n$ pairs, each satisfying $\langle v_i - v_j, u \rangle \ge 2\sigma/\sqrt{d}$. Its *matching graph* is the multigraph union of those matchings.

**Definition ($k$-core).** For a set of points $(\sigma, \delta, c')$-matching covered with matching graph $M$, the *$k$-core* $S_k$ consists of the points $v$ that are $(k\,\sigma/(2\sqrt{d}), 1/2)$-covered by points within $k$ hops of $v$ in $M$.

**Lemma.** For every set of $n$ points $(\sigma, \delta, c')$-matching covered by $\mathcal{M}$ with matching graph $M$, there are positive constants $a = a(\delta, c')$ and $b = b(\delta, c')$ such that for every $k \ge 1$, either $\lvert S_k \rvert \ge a^k n$, or some pair $(v_i, v_j)$ at distance at most $k$ in $M$ has $\lVert v_i - v_j \rVert \ge b\sigma/\sqrt{k}$.

**Theorem.** For $0 < c < 1$ and $n \ge 2$, set-find finds a $\Delta$-separated set for a $c$-spread unit $\ell_2^2$ representation with constant probability, for some $\Delta = \Omega(1/\log^{2/3} n)$.

The source states the theorem for a $c$-spread representation without restricting $c$; the spread condition is vacuous for $c \ge 1$, since its right-hand side is then not positive, so the restriction $0 < c < 1$ is a correction made here.

## Depends on

- [Spread representations and Δ-separated sets](delta-separated-sets-and-spread-representations.md)

## Proof depends on

Not broken down here.

## Expansion

The theorem follows from the lemma with Lemma 3, that a failing set-find leaves a matching cover, Lemma 6, that step 1 does not halt, and Lemma 5 for the final union bound. Lemma 6 is stated for $c < 1/3$; this loses nothing, since a $c$-spread representation is $c_0$-spread for every $0 < c_0 \le \min(c, 1 - c)$. The lemma itself rests on the uniform matching covers of Definition 5, Lemma 4, the concentration and boosting results Lemma 9 and Claim 13, and Lemmas 10 and 11. Pages for those are what this statement needs.

## Remarks

The source's claims beyond the statement above. On a later strengthening: "the aforementioned paper by J. R. Lee [2005] strengthened Case (1) of the lemma to show the existence of $S_k$ of size at least $\lvert M \rvert / 2$, and thus that Case (2) meets the stronger condition that $\lVert v_i - v_j \rVert \ge g\sigma$ for some constant $g$. This implies that SET-FIND without any modification finds large $(1/\sqrt{\log n})$-separated sets." (Section 3.4, p. 5:15.)

## Sources

- S. Arora, S. Rao and U. Vazirani, "Expander flows, geometric embeddings and graph partitioning", *Journal of the ACM* 56(2) (2009), Article 5, pp. 5:1–5:37, doi:[10.1145/1502793.1502794](https://doi.org/10.1145/1502793.1502794); the published article, open on an author's page at [berkeley.edu](https://people.eecs.berkeley.edu/~vazirani/pubs/arvjacm.pdf): Section 3, set-find, p. 5:11; Section 3.2, Definitions 4 and 6 and Lemma 3, pp. 5:12–5:13; Section 3.4, Definition 8, Lemma 7 and Theorem 8, pp. 5:14–5:15.
