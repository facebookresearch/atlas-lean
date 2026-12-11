# Local holomorphic labels at a constant number of distinct slice zeros

Let $f$ be holomorphic on $U'\times D$ for domains $U'\subseteq\mathbb C^{n-1}$ and $D\subseteq\mathbb C$. Suppose every slice over $U'$ has precisely $m\ge1$ geometrically distinct zeros in $D$. Near each parameter there is an open neighborhood $V'\subseteq U'$ on which the zeros can be labeled by holomorphic functions $\alpha_1,\ldots,\alpha_m$. With positive integers $k_j$ and a nowhere-zero holomorphic function $u$ on $V'\times D$, the factorization there is

$$f(z',w)=u(z',w)\prod_{j=1}^m (w-\alpha_j(z'))^{k_j}.$$

The labels and indexing are local in the parameter.

## Depends on

- [Geometrically distinct zeros on a vertical slice](zeros-on-a-vertical-slice.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md)

## Proof depends on

- [A vertical zero count on one disc for all nearby parameters](constant-count-on-a-small-cylinder.md): use translated, disjoint discs about the distinct zeros at the base parameter and intersect the finitely many parameter neighborhoods; each disc retains its positive count with multiplicity.
- [A geometrically unique zero varies holomorphically](geometrically-unique-zero.md): once one distinct zero has been isolated in each small disc, the unique-zero result yields each local holomorphic label.

## Expansion

Attach the assembly in Proposition 6.3.2 (p. 177): the constant geometric count leaves one distinct zero in each disc and none outside, and local preparation extends the quotient across the labeled graphs as a holomorphic unit.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §6.3, Proposition 6.3.2 and the discussion and Exercise 6.3.2 on p. 177.
