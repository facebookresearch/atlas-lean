# Parameters with the maximal number of geometrically distinct zeros form an open set

Let $U'\subseteq\mathbb C^{n-1}$ be a domain, $D\subseteq\mathbb C$ a bounded domain, and $f$ holomorphic on $U'\times D$. Assume the zero set is nonempty and has no limit point on $U'\times\partial D$. Count the distinct points of each fiber at which $f(z',w)=0$, without their multiplicities, and let $m$ be the largest of these counts. The set $U'_m$ of parameters attaining $m$ is nonempty and open in $U'$. The number $m$ may be smaller than the common total zero count with multiplicity.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md)
- [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Product topology](../../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md): boundary accumulation is tested with both the parameter and the fiber point varying.
- [Multiplicity of a root of $f = w$](../../../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md)

## Proof depends on

- [Constancy of the total zero count when zeros cannot escape the bounded fiber](total-number-of-zeros-in-the-fiber.md): the finite positive total count bounds the geometric count, so its maximum is attained.
- [Argument principle on a closed disc](../../../cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/argument-principle-closed-ball-general.md): on disjoint small circles about the $m$ roots at the maximizing parameter, the normalized integrals remain positive integers with their original values. Each circle therefore retains at least one distinct root; maximality gives exactly $m$ in total.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §6.3, proof of Theorem 6.3.3, pp. 178–179 (the maximum and openness of its locus).
