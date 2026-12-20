# A meromorphic function on an open plane set is a global holomorphic quotient

If $U\subseteq\mathbb C$ is open and $f$ is meromorphic there (holomorphic off a subset $S$ with no limit point in $U$, with a pole at each point of $S$), then there are holomorphic functions $g,h$ on $U$ representing $f$ as $g/h$. One may choose $h$ with zeros exactly at the poles of $f$, with matching orders. The product $fh$ off those points then extends holomorphically to give $g$; the quotient at a pole is read meromorphically. Connectedness is not needed for this representation.

## Depends on

- [A pole is a quotient $g(z)/(z - z_0)^m$ with $g(z_0) \neq 0$](../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/pole-as-quotient-by-a-power.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Multiplicity of a root of $f = w$](../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md)
- [Topological space](../../../Topology/topological-spaces/topological-space.md)
- [Isolated singularity, removable singularity, pole and essential singularity](../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/isolated-singularity-and-its-types.md)

## Proof depends on

- [Prescribing zero orders on an arbitrary open subset of the plane](prescribed-zero-orders-in-an-open-set.md): choose the denominator with exactly the desired pole-canceling zeros.
- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/riemann-removable-singularity.md): multiplication by the matching zero order removes the local pole, producing the holomorphic numerator.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §8.2.3, Corollary 8.2.8, proof and Remark 8.2.9, p. 207; §5.2, Corollary 5.2.3(i), p. 126. The definition on an open set is Definition 5.2.8, p. 130.
