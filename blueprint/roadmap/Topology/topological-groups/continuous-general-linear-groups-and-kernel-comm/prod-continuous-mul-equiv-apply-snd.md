# Prod Continuous Mul Equiv apply snd

Let $I$ be a finite index type with decidable equality, and $R$, $S$ semirings, each with an arbitrary topology. Give the matrices $\mathrm{M}_I(R)$ the product (entrywise) topology and the general linear group $\mathrm{GL}_I(R)$ the topology it carries as the group of units of $\mathrm{M}_I(R)$, and likewise for $S$ and for the product semiring $R \times S$. The [continuous product equivalence](prod-continuous-mul-equiv.md) is the group isomorphism $\Phi \colon \mathrm{GL}_I(R \times S) \cong \mathrm{GL}_I(R) \times \mathrm{GL}_I(S)$ sending a matrix to its two coordinate matrices. It is a homeomorphism for these topologies. For $g \in \mathrm{GL}_I(R \times S)$, the second component of $\Phi(g)$ is the image of $g$ under the second projection $R \times S \to S$ applied entrywise: $\Phi(g)_2 = (g_{ij}.2)_{i,j}$.

## Sources

- [`Matrix.GeneralLinearGroup.prodContinuousMulEquiv_apply_snd`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Algebra/Group/Matrix/GeneralLinearGroup.lean#L107).
