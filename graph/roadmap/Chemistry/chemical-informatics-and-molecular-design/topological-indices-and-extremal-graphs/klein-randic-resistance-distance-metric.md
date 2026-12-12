# Klein-Randic Resistance Distance Metric Theorem

On a connected graph with unit edge resistances, effective resistance is a metric on the vertices that never exceeds shortest-path distance, with equality exactly for pairs joined by a unique path; hence the Kirchhoff index of a tree equals its Wiener index.

Let $G=(V,E)$ be a finite simple connected graph with vertices $1,\dots,n$, $n\ge 1$, let $L=D-A$ be its Laplacian matrix (degree matrix minus adjacency matrix), let $L^{+}$ be the Moore-Penrose pseudoinverse of $L$, and let $e_i$ denote the $i$-th standard basis vector of $\mathbb{R}^n$. The resistance distance between vertices $i$ and $j$ is

$$
\Omega(i,j)=(e_i-e_j)^{\top}L^{+}(e_i-e_j),
$$

which equals the effective electrical resistance between $i$ and $j$ when every edge is a resistor of resistance $1$. Let $d(i,j)$ be the shortest-path distance. Then:

1. $\Omega$ is a metric on $V$: $\Omega(i,i)=0$, $\Omega(i,j)=\Omega(j,i)$, $\Omega(i,j)>0$ for $i\neq j$, and $\Omega(i,k)\le\Omega(i,j)+\Omega(j,k)$ for all $i,j,k\in V$.
2. For all $i,j\in V$ one has $\Omega(i,j)\le d(i,j)$, with equality if and only if $G$ contains exactly one path from $i$ to $j$ (equivalently, every edge of a shortest $i$-$j$ path is a bridge of $G$).
3. Consequently, if $G$ is a tree then $\Omega(i,j)=d(i,j)$ for all $i,j$, and the Kirchhoff index $\operatorname{Kf}(G)=\sum_{i<j}\Omega(i,j)$ equals the Wiener index $W(G)=\sum_{i<j}d(i,j)$.

## Context
Resistance distance gives a cycle-sensitive alternative to the shortest-path metric on molecular graphs, and its total, the Kirchhoff index, is a standard descriptor of molecular cyclicity. The comparison with graph distance shows that resistance and topological distance agree exactly on acyclic parts of a molecule.

## Depends on
None.

## Proof depends on
None.

## Expansion
For connected $G$ the matrix $L^{+}$ is positive semidefinite with kernel spanned by the all-ones vector, and $e_i-e_j$ is a nonzero vector orthogonal to that kernel when $i\neq j$, which gives positivity and symmetry. The triangle inequality follows by expanding $\Omega(i,k)=\Omega(i,j)+\Omega(j,k)+2(e_i-e_j)^{\top}L^{+}(e_j-e_k)$ and noting that the cross term is $u_i-u_j\le 0$, where $u=L^{+}(e_j-e_k)$ is a potential that is harmonic away from $j$ and $k$ and so attains its maximum at $j$ by the discrete maximum principle. The bound $\Omega(i,j)\le d(i,j)$ follows from Thomson's principle (effective resistance is the minimum energy $\sum_e f_e^2$ over unit $i$-$j$ flows), using the unit flow along a shortest path; equality holds iff this path flow is the electrical flow, and since potentials strictly decrease along the path this happens iff no route avoiding the path's edges joins two of its vertices, i.e. iff the $i$-$j$ path is unique. Prerequisites include the pseudoinverse of a symmetric matrix and its kernel, Thomson's principle with uniqueness of the energy minimizer, the discrete maximum principle, and the characterization of bridges in a tree.

## Sources
- D. J. Klein, M. Randic, Resistance distance, Journal of Mathematical Chemistry 12 (1993) 81-95. [doi:10.1007/BF01164627](https://doi.org/10.1007/BF01164627)
