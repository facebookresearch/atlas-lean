# Harer's one-face cell sum for $\mathcal M_{g,1}$

Fix an integer $g\ge 1$. Let $G$ range over isomorphism classes of connected
ribbon graphs of genus $g$ with one face and all vertex valences at least three.
Loops and multiple edges are allowed. Write $m(G)$ for the number of edges.
The group $\operatorname{Aut}(G)$ preserves the pairing of half-edges and the
cyclic orders at the vertices; it need not act faithfully on edge lengths.

In the metric ribbon graph decomposition of
$\mathcal M_{g,1}(\mathbb C)\times\mathbb R_{>0}$, take the slice of perimeter
one. The orbicell for $G$ is the quotient by $\operatorname{Aut}(G)$ of the
open simplex of lengths $\ell_e>0$ satisfying $2\sum_e\ell_e=1$.
The orbifold Euler characteristic of the open one-pointed stack is

$$
\chi_{g,1}
=\sum_G\frac{(-1)^{m(G)-1}}{|\operatorname{Aut}(G)|}
=\sum_{m=2g}^{6g-3}\frac{(-1)^{m-1}}{2m}\,d_g(m).
$$

Here $d_g(m)$ counts pairings $\tau$ of the sides of an oriented $2m$-gon
numbered in boundary order, glued in pairs with opposite boundary directions.
For $\gamma=(1\;2\;\cdots\;2m)$ the vertex permutation $\gamma\circ\tau$
must have $m+1-2g$ cycles, **each of length at least three**. The starting side
is distinguished; the count is not taken modulo rotations.

## Depends on

- [Virtual Euler characteristic of the open moduli stack](virtual-euler-characteristic-of-open-moduli.md)
- [Metric ribbon graphs and the orbicell decomposition](../witten-kontsevich-and-kdv/metric-ribbon-graphs-and-orbicell-decomposition.md)
- [Boundary permutation of a chord diagram](../../../../../Combinatorics/set-partitions/genus-of-a-set-partition/boundary-perm.md)

## Proof depends on

- [Boundary components as cycles of the boundary permutation](../../../../../Combinatorics/set-partitions/genus-of-a-set-partition/boundary-count-eq-cycle-quotient-count.md)
- [Rooting a unicellular map and reading its facial cycle](../../../../../Biology/bioinformatics/rna-secondary-structure/rna-and-protein-structure-combinatorics/shapes-of-topological-rna-structures/unicellular-map-generating-function-of-genus-g.md)

## Sources

- J. Harer and D. Zagier, [*The Euler characteristic of the moduli space of curves*](https://doi.org/10.1007/BF01390325), Invent. Math. 85 (1986), §1 (not read; unverified).
