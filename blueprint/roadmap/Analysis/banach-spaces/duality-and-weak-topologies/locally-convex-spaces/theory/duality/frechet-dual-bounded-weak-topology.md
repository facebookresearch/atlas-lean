# The compact-convergence topology is the bounded-weak topology on a Fréchet dual

Let E be a Fréchet space and put the strong bounded sets on E′. The compact-convergence topology is the finest topology on E′ whose induced topology on every such bounded set is sigma(E′,E). The competing topology need not itself be a vector-space topology.

## Proof sketch

Bounded subsets are equicontinuous, so compact and pointwise convergence agree there. For the converse, take decreasing closed disk neighborhoods U_n in E and a competing open W∋0. Inductively choose finite B_n⊆U_n so the polar A_n°={f:|f(x)|≤1 for all x∈A_n} of the cumulative finite test set cuts $U_{n+1}°$ inside W; weak compactness of that polar supplies each finite choice. The union of B_n with zero is compact, and its polar lies in W.

## Depends on

- [Fréchet spaces](../foundations/frechet-space.md)
- [The bounded-convergence operator topology](bounded-convergence-operator-space.md)
- [Weak-star topology on the continuous dual](../../../../../../Topology/topological-modules/weak-star-topology.md)

## Proof depends on

- [Baire topological vector spaces are seminorm-barrelled](../barrelled-spaces/baire-spaces-are-barrelled.md)
- [Barrelledness and bounded subsets of the weak dual](../barrelled-spaces/weak-dual-boundedness-criterion.md)
- [Pointwise and compact convergence agree on equicontinuous families](equicontinuous-pointwise-and-compact-convergence.md)
- [Neighborhood polars are weak-star compact](equicontinuous-dual-polar-compactness.md)

## Sources

- Jean Dieudonné and Laurent Schwartz, La dualité dans les espaces (F) et (LF), Annales de l’Institut Fourier 1 (1949), 61–101 — [source edition](https://www.numdam.org/item/AIF_1949__1__61_0.pdf), Theorem5 and its finite-polar lemma, pp.84–85, full proof.
