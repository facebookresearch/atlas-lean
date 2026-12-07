# To Mul Equiv prod Continuous Mul Equiv

Let $I$ be a finite index type with decidable equality, and $R$, $S$ semirings, each with an arbitrary topology. Give the matrices $\mathrm{M}_I(R)$ the product (entrywise) topology and the general linear group $\mathrm{GL}_I(R)$ the topology it carries as the group of units of $\mathrm{M}_I(R)$, and likewise for $S$ and for the product semiring $R \times S$. The [continuous product equivalence](prod-continuous-mul-equiv.md) is the group isomorphism $\Phi \colon \mathrm{GL}_I(R \times S) \cong \mathrm{GL}_I(R) \times \mathrm{GL}_I(S)$ sending a matrix to its two coordinate matrices. It is a homeomorphism for these topologies. Forgetting the topologies, $\Phi$ is the group isomorphism [`prodSemiringEquiv`](../../../GroupTheory/linear-groups/stabilized-general-linear-groups-and-matrix-comm/prod-semiring-equiv.md) $\mathrm{GL}_I(R \times S) \cong \mathrm{GL}_I(R) \times \mathrm{GL}_I(S)$, which sends a matrix to its two coordinate matrices.

## Sources

- [`Matrix.GeneralLinearGroup.toMulEquiv_prodContinuousMulEquiv`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Algebra/Group/Matrix/GeneralLinearGroup.lean#L85).
