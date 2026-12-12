# Set-find reaches a separation of order log^(−2/3) n

The first stage of the structure theorem's proof: the procedure that projects on a random direction and deletes close matched pairs already achieves a separation of order $\log^{-2/3} n$.

**Setting.** Directions $u$ are drawn uniformly from the unit sphere $S^{d-1}$ of the ambient space $\mathbb{R}^d$ the points live in. The source's procedure *set-find*, given a separation parameter $\Delta$, projects the points on a random direction, takes the two extreme sets it cuts off, and repeatedly deletes pairs across them that are closer than $\Delta$.

**Definition (matching cover).** A *$(\sigma, \delta, c')$-matching cover* of a set of points in $\mathbb{R}^d$ is a set $\mathcal{M}$ of matchings such that, for at least a fraction $\delta$ of directions $u$, there is a matching $M_u \in \mathcal{M}$ of at least $c'n$ pairs with $\langle v_i - v_j, u \rangle \ge 2\sigma/\sqrt{d}$ for every pair in it. Its *matching graph* is the multigraph union of all the matchings.

**Lemma.** For every set of $n$ points that is $(\sigma, \delta, c')$-matching covered with matching graph $M$, there are positive constants $a = a(\delta, c')$ and $b = b(\delta, c')$ such that for every $k \ge 1$, either $\lvert S_k \rvert \ge a^k n$, or some pair $(v_i, v_j)$ at distance at most $k$ in $M$ has $\lVert v_i - v_j \rVert \ge b\sigma/\sqrt{k}$.

**Theorem.** Set-find finds a $\Delta$-separated set for a [$c$-spread unit $\ell_2^2$ representation](delta-separated-sets-and-spread-representations.md) with constant probability, for some $\Delta = \Omega(1/\log^{2/3} n)$.

## Depends on

- [Spread representations and Δ-separated sets](delta-separated-sets-and-spread-representations.md)

## Proof depends on

Not broken down here.

## Expansion

The theorem follows from the lemma together with the source's Lemma 3, that a failing set-find leaves a matching cover. The lemma itself is proved in Section 4.3 from the covering machinery of Sections 3.2 and 4: the uniform matching covers of Definition 5, and Lemmas 10 and 11. Pages for Lemma 3, for the covering notions and for that proof would carry it.

## Remarks

The source's claims beyond the statement above. On a later strengthening: "the aforementioned paper by J. R. Lee [2005] strengthened Case (1) of the lemma to show the existence of $S_k$ of size at least $\lvert M \rvert / 2$, and thus that Case (2) meets the stronger condition that $\lVert v_i - v_j \rVert \ge g\sigma$ for some constant $g$. This implies that SET-FIND without any modification finds large $(1/\sqrt{\log n})$-separated sets." (Section 3.3.)

## Sources

- S. Arora, S. Rao and U. Vazirani, "Expander flows, geometric embeddings and graph partitioning", *Journal of the ACM* 56(2) (2009), Article 5, pp. 5:1–5:37, doi:[10.1145/1502793.1502794](https://doi.org/10.1145/1502793.1502794); the published article, open on an author's page at [berkeley.edu](https://people.eecs.berkeley.edu/~vazirani/pubs/arvjacm.pdf): Section 3.2, Definition 4 and Lemma 3, p. 5:12; Section 3.3, Lemma 7, p. 5:14, and Theorem 8, p. 5:15; set-find itself on p. 5:11.
