# Gutman Sombor Index Extremal Trees and Zagreb Comparison

Among trees on $n$ vertices the path minimizes and the star maximizes the Sombor index $SO(G)$, and every graph satisfies $M_1(G)/\sqrt2\le SO(G)\le M_1(G)$, where $M_1(G)$ is the first Zagreb index.

For a finite simple graph $G=(V,E)$ with vertex degrees $d_v$, define the Sombor index and the first Zagreb index by

$$
SO(G)=\sum_{uv\in E}\sqrt{d_u^2+d_v^2},\qquad M_1(G)=\sum_{v\in V}d_v^2=\sum_{uv\in E}\left(d_u+d_v\right).
$$

1. For every tree $T$ on $n\ge 1$ vertices, $SO(P_n)\le SO(T)\le SO(K_{1,n-1})$, where $P_n$ is the path and $K_{1,n-1}$ the star on $n$ vertices; for $n\ge 4$ the left equality holds if and only if $T\cong P_n$ and the right equality if and only if $T\cong K_{1,n-1}$. Explicitly $SO(K_{1,n-1})=(n-1)\sqrt{(n-1)^2+1}$ for $n\ge 2$ and $SO(P_n)=2\sqrt5+2\sqrt2\,(n-3)$ for $n\ge 3$.
2. For every finite simple graph $G$,

$$
\frac{M_1(G)}{\sqrt2}\le SO(G)\le M_1(G),
$$

with equality on the left if and only if $d_u=d_v$ for every edge $uv$ (equivalently, every component with an edge is regular), and equality on the right if and only if $G$ has no edges.

## Context
The Sombor index arises from a geometric interpretation of each bond as a vector of the two end-degrees and has quickly become a standard degree-based descriptor. These results locate its extremal acyclic molecules and compare it with the classical first Zagreb index.

## Depends on
None.

## Proof depends on
None.

## Expansion
Part 2 is edgewise: for real numbers $a,b\ge 1$ one has $(a+b)/\sqrt2\le\sqrt{a^2+b^2}<a+b$, with equality on the left iff $a=b$, and summing over edges with the edge-sum form of $M_1$ gives the bounds and their equality cases. For part 1, Gutman's argument uses graph transformations on trees, such as moving pendant paths and branches, under which the Sombor index changes monotonically, using that $\sqrt{x^2+y^2}$ is increasing in each variable and convex; repeated application turns any tree into the path while decreasing $SO$ and into the star while increasing it, strictly unless the tree is already extremal. The explicit values follow by counting edge types: every edge of the star has degrees $(1,n-1)$, and the path has two edges of type $(1,2)$ and $n-3$ of type $(2,2)$. Prerequisites include the edgewise inequality, the edge-sum form of $M_1$, the tree transformations with their effect on degrees, and a termination argument for repeated transformations.

## Sources
- I. Gutman, Geometric approach to degree-based topological indices: Sombor indices, MATCH Communications in Mathematical and in Computer Chemistry 86 (2021) 11-16. [MATCH article PDF](https://match.pmf.kg.ac.rs/electronic_versions/Match86/n1/match86n1_11-16.pdf)
- K. C. Das, A. S. Cevik, I. N. Cangul, Y. Shang, On Sombor index, Symmetry 13 (2021) 140. [doi:10.3390/sym13010140](https://doi.org/10.3390/sym13010140)
