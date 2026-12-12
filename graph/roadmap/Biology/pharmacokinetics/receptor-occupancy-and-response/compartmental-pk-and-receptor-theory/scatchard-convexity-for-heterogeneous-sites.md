# Scatchard linearization and convexity criterion for heterogeneous binding

For one class of independent binding sites, bound over free is linear in bound (the Scatchard line); for several classes with distinct affinities, the Scatchard plot is strictly convex, so upward curvature diagnoses heterogeneity of noncooperative sites.

Let a ligand bind $m\ge1$ classes of independent noncooperative sites with capacities $B_k>0$ and dissociation constants $K_k>0$, so that bound ligand is $B(F)=\sum_{k=1}^mB_kF/(K_k+F)$ at free concentration $F>0$, and consider $B/F$ as a function of $B$ along this curve.

**Theorem (Scatchard, 1949).** Under the hypotheses above, if $m=1$ then

$$
\frac BF=\frac{B_1-B}{K_1},
$$

a straight line, and if at least two of the $K_k$ are distinct then $B/F$ is a strictly convex function of $B$ on $(0,\sum_kB_k)$. For a single class of sites with positive cooperativity (Hill coefficient greater than one) the Scatchard plot instead has an interior maximum.

## Depends on

None.

## Proof depends on

- [Equilibrium occupancy of one class of independent binding sites](../../../biochemistry/molecular-foundations/ligand-binding-equilibria/single-class-binding-isotherm.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Single-class binding isotherm and its Scatchard transform as a straight line
2. Mixture of independent classes and the second derivative of bound over free as a function of bound
3. Strict convexity for heterogeneous noncooperative sites and the contrasting shape for positive cooperativity

## Sources

- [G. Scatchard, *The attractions of proteins for small molecules and ions*, Ann. N. Y. Acad. Sci. 51 (1949), 660-672](https://doi.org/10.1111/j.1749-6632.1949.tb27297.x)
