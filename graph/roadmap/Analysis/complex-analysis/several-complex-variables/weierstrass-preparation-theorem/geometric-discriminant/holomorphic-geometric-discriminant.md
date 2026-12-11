# A holomorphic discriminant detects exactly the drop in the distinct-root count

Let $U'\subseteq\mathbb C^{n-1}$ be a domain, $D\subseteq\mathbb C$ a bounded domain, and $f$ holomorphic on $U'\times D$. Assume the zero set is nonempty and has no limit point on $U'\times\partial D$. Let $m$ be the maximum number of distinct zeros in a fiber. There is a holomorphic function $\Delta:U'\to\mathbb C$, not identically zero, for which

$$\Delta(z')=0\quad\Longleftrightarrow\quad \#\{w\in D:f(z',w)=0\}<m.$$

On the locus of maximal count one can take $\Delta=\prod_{j\ne k}(\alpha_j-\alpha_k)$ using the $m$ distinct local root values, each listed only once. The product is over **ordered** pairs; for $m=1$ it is $1$. Extend it by zero on the exceptional set. This does not assert that the individual roots can be labeled holomorphically on the whole base. A polynomial discriminant formed from a list with repetitions could vanish even on the maximal-count locus.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md)
- [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Multiplicity of a root of $f = w$](../../../entire-functions/tur-n-s-three-value-problem/root-mult.md)

## Proof depends on

- [Parameters with the maximal number of geometrically distinct zeros form an open set](maximal-distinct-count-is-open.md): on the open maximal-count locus the local holomorphic labels from Proposition 6.3.2 give a product invariant under relabeling.
- [Rouché's theorem on a disc](../../../cauchy-theory/rouch-s-theorem/rouche-closed-ball.md): about an exceptional fiber, surround its distinct roots by arbitrarily small disjoint circles. Every nearby maximal fiber has two roots in at least one cluster. Those differences can be made arbitrarily small while all other differences are bounded by the diameter of the fiber domain.
- [Constancy of the total zero count when zeros cannot escape the bounded fiber](total-number-of-zeros-in-the-fiber.md): all multiplicities are accounted for on the small circles, so roots cannot disappear through the boundary and no exterior cluster is missed.

## Expansion

Attach the local-label result (Proposition 6.3.2, pp. 176–177) and the several-variable zero-set form of Radó’s theorem (Theorem 2.4.12, pp. 88–89), which makes the continuous zero extension holomorphic on p. 180.

## Related topics

- [Is Connected set Of ne zero](../../zero-sets-of-holomorphic-functions/is-connected-set-of-ne-zero.md): once the discriminant is holomorphic and not identically zero, its nonzero set is connected.
- [The complement of the zero set is dense](../../zero-sets-of-holomorphic-functions/subset-closure-set-of-ne-zero.md): its nonzero set is also dense in the base.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §6.3, Theorem 6.3.3 and proof, pp. 178–180; comparison with the discriminant counting repeated roots on p. 180. Proposition 6.3.2 on pp. 176–177 and Theorem 2.4.12 on pp. 88–89 are used in the proof.
