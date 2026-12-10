# Classification of the simply laced Dynkin diagrams

Let $\Gamma$ be a nonempty finite connected undirected graph without loops; parallel edges are allowed. Number its vertices and write $R_{ij}$ for the number of edges between $i$ and $j$. Write $I$ for the identity matrix. Then $2I-R$ is positive definite over $\mathbb R$ if and only if $\Gamma$ is one of the following **simply laced Dynkin diagrams**, up to graph isomorphism:

- $A_n$ ($n\ge 1$): a path on $n$ vertices.
- $D_n$ ($n\ge 4$): three paths of lengths $1,1,n-3$ joined at a common end.
- $E_6,E_7,E_8$: three paths joined in the same way, of lengths $(1,2,2)$, $(1,2,3)$ and $(1,2,4)$, respectively.

Lengths here count edges; the three paths share only their common end.

## Proof depends on

- [Sylvester's criterion](../../../LinearAlgebra/positive-definite-matrices/sylvester-s-criterion/pos-def-iff-leading-principal-minors-pos.md)

## Expansion

Attach the determinant computations and the excluded subgraphs from Problem 6.1.3(a)–(f).

## Sources

- P. Etingof et al., [*Introduction to Representation Theory*](https://math.mit.edu/~etingof/reprbook.pdf), Student Mathematical Library 59, authors’ book copy, §6.1, Problem 6.1.3, Definition 6.1.4 and the classification displayed just after it, pp. 150–152.
