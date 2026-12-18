# A holomorphic discriminant detects exactly the drop in the distinct-root count

Let $U'\subseteq\mathbb C^{n-1}$ be a domain, $D\subseteq\mathbb C$ a bounded domain, and $f$ holomorphic on $U'\times D$. Assume the zero set is nonempty and has no limit point on $U'\times\partial D$. Let $m$ be the maximum number of distinct zeros in a fiber. There is a holomorphic function $\Delta:U'\to\mathbb C$, not identically zero, for which

$$\Delta(z')=0\quad\Longleftrightarrow\quad \#\{w\in D:f(z',w)=0\}<m.$$

On the locus of maximal count one can take $\Delta=\prod_{j\ne k}(\alpha_j-\alpha_k)$ using the $m$ distinct local root values, each listed only once. The product is over **ordered** pairs; for $m=1$ it is $1$. Extend it by zero on the exceptional set. This does not assert that the individual roots can be labeled holomorphically on the whole base. A polynomial discriminant formed from a list with repetitions could vanish even on the maximal-count locus.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md)
- [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Product topology](../../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md): boundary accumulation is tested with both the parameter and the fiber point varying.

## Proof depends on


- [Parameters with the maximal number of geometrically distinct zeros form an open set](maximal-distinct-count-is-open.md): isolate each root on a small disc. On a neighborhood in the maximal-count locus there is just one distinct root in each disc and its multiplicity is constant.
- [Weierstrass preparation theorem](../../weierstrass-preparation.md): The coefficient of next-to-leading degree gives the unique local root in Proposition 6.3.1 (p. 177). The discriminant proof on p. 179 takes the several local labels from Proposition 6.3.2; their ordered-pair product is invariant under relabeling.
- [Argument principle on a closed disc](../../../cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/argument-principle-closed-ball-general.md): The small-circle counts persist at a limiting exceptional fiber. Subtracting their sum from the enclosing-contour count gives zero nearby; hence no roots lie between the contours. A pair in one small disc must coalesce along a subsequence, and the other factors stay bounded (p. 179).
- [Constancy of the total zero count when zeros cannot escape the bounded fiber](total-number-of-zeros-in-the-fiber.md): all multiplicities are accounted for on the small circles, so roots cannot disappear through the boundary and no exterior cluster is missed.
- [Radó’s theorem on holomorphy across the zero set](../../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/upper-circle-means-and-removal-on-the-zero-set/holomorphy-across-the-zero-set.md)
- [A unique fiber zero depends holomorphically on the parameter](unique-fiber-zero-is-holomorphic.md)

## Expansion

The extension by zero on p. 180 requires Radó’s theorem in several variables (Theorem 2.4.12, pp. 88–89). The planar theorem supplies the one-variable case, while the passage to several variables is Exercise 2.4.31, p. 89.

The ordered-pair product on p. 179 requires simultaneous local holomorphic labels for all distinct fiber zeros where their number is constant. Proposition 6.3.2, p. 177, gives these labels together with a local factorization with fixed positive multiplicities; its proof is Exercise 6.3.2 on the same page. Proposition 6.3.1 supplies the unique-zero case, not the simultaneous labeling statement.

## Related topics

- [Is Connected set Of ne zero](../../zero-sets-of-holomorphic-functions/is-connected-set-of-ne-zero.md): once the discriminant is holomorphic and not identically zero, its nonzero set is connected.
- [The complement of the zero set is dense](../../zero-sets-of-holomorphic-functions/subset-closure-set-of-ne-zero.md): its nonzero set is also dense in the base.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §6.3, Theorem 6.3.3 and proof, pp. 178–180; comparison with the discriminant counting repeated roots on p. 180. The proof uses Propositions 6.3.1–2, pp. 176–177 (Proposition 6.3.2 is on p. 177), and Theorem 2.4.12, pp. 88–89. The proof of the local labeling statement, Proposition 6.3.2, is posed in Exercise 6.3.2, p. 177.
