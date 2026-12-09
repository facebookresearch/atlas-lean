# Homologyπ eq zero iff exists boundary

Let $R$ be a ring with a topology, $c$ a complex shape on an index type $\iota$, and $K$ a homological complex of shape $c$ in `TopModuleCat R`, the category of topological $R$-modules and continuous linear maps; homology, cycles and boundaries are those of $K$ in `TopModuleCat R`. For indices $i, j$ with $i$ the predecessor of $j$ in $c$ (`c.prev j = i`) and a cycle $z \in Z_j(K)$, the homology class of $z$ is zero if and only if there is $b \in K_i$ with $d_{ij}(b)$ equal to the image of $z$ in $K_j$.

## Sources

- [`HomologicalComplex.homologyπ_eq_zero_iff_exists_boundary`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Algebra/Category/ModuleCat/Topology/Homology.lean#L121).
