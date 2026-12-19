# One distinct zero per isolating disc at constant geometric count

**Lemma (Lebl, §6.3, Proposition 6.3.2 and the proof of Theorem 6.3.3, pp. 177–179).** Let $n\ge 2$ be an integer, let $U'\subseteq\mathbb C^{n-1}$ and $D\subseteq\mathbb C$ be domains, and let $f:U'\times D\to\mathbb C$ be holomorphic. Suppose there is an integer $m\ge 1$ such that the slice $w\mapsto f(z',w)$ has exactly $m$ distinct zeros in $D$ for every $z'\in U'$. Fix $p'\in U'$ and list its slice zeros as $a_1,\ldots,a_m$. Choose open discs $B_1,\ldots,B_m$ with pairwise disjoint closures contained in $D$ and with $a_j\in B_j$ for each $j=1,\ldots,m$. There is an open neighborhood $V'\subseteq U'$ of $p'$ such that every slice over $V'$ has exactly one distinct zero in each of these discs and no zeros elsewhere in $D$.

## Depends on

- [Geometrically distinct zeros on a vertical slice](zeros-on-a-vertical-slice.md)

## Proof depends on

- [A vertical zero count on one disc for all nearby parameters](constant-count-on-a-small-cylinder.md)

## Proof

At $p'$ each disc contains its designated zero, and no disc boundary meets a zero. The zero count with multiplicity on each disc therefore stays equal to its positive value at $p'$ on some parameter neighborhood. Intersect these finitely many neighborhoods. Every slice there has at least one zero in each disc, which already accounts for $m$ distinct zeros. A second distinct zero in any disc, or a zero outside their union, would exceed the assumed count.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*, v4.5, §6.3, Proposition 6.3.2 and Exercise 6.3.2, p. 177](https://www.jirka.org/scv/scv.pdf#page=177), for the constant distinct-count setting.
- Jiří Lebl, [*Tasty Bits of Several Complex Variables*, v4.5, §6.3, proof of Theorem 6.3.3, pp. 178–179](https://www.jirka.org/scv/scv.pdf#page=178), for the disjoint contours and the counting argument at a slice attaining the maximal distinct-zero count.
