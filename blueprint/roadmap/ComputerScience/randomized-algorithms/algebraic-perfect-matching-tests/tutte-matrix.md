# The Tutte matrix of a graph

Let $R$ be a commutative ring and $G$ a simple graph on the vertex set $\{0, \dots, n-1\}$, with its order. Take one indeterminate $x_{ij}$ for each pair of vertices $i < j$, whether or not $ij$ is an edge. The **Tutte matrix** $T_G$ of $G$ is the $n \times n$ matrix over the polynomial ring $R[x_{ij} : i < j]$ with $(T_G)_{ij} = x_{ij}$ if $ij \in E(G)$ and $i < j$, $(T_G)_{ij} = -x_{ji}$ if $ij \in E(G)$ and $i > j$, and $(T_G)_{ij} = 0$ otherwise, on the diagonal included. For $n = 0$ it is the empty matrix.

## Remarks

Gupta (Section 8.2.1, Definition 8.9) defines the Tutte matrix of a graph on $n$ vertices with these entries, each variable $x_{i,j}$ with $i < j$ occurring twice, once above the diagonal and once, negated, below it; the matrix was introduced by Tutte (1947). Here the coefficients may come from any commutative ring.

The Tutte matrix is [skew-symmetric](transpose-tutte-matrix.md), and $\det T_G$ [has total degree at most $n$](total-degree-det-tutte-matrix-le.md).

## Sources

- W. T. Tutte, "The Factorization of Linear Graphs", Journal of the London Mathematical Society 22, 1947.
- L. Lovász, "On Determinants, Matchings, and Random Algorithms", Fundamentals of Computation Theory (FCT 1979), Akademie-Verlag, 1979.
- A. Gupta, *Advanced Algorithms*, lecture notes for CMU 15-850, Fall 2020, <https://www.cs.cmu.edu/~15850/notes/cmu850-f20.pdf>, Section 8.2.1, Definition 8.9 (the Tutte matrix: $x_{i,j}$ above the diagonal for an edge, $-x_{j,i}$ below it, $0$ for a nonedge and on the diagonal).
