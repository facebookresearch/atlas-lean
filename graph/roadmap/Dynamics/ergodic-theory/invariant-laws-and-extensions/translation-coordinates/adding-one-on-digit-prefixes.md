# Adding one on digit prefixes

For an integer $b\ge 2$, give $X=\{0,\ldots,b-1\}^{\mathbb N}$ the product topology of discrete digits, indexed from zero. Define $T:X\to X$ as follows. If $j$ is the first index with $x_j<b-1$, replace the digits before $j$ by zeros, increase $x_j$ by one and leave the later digits unchanged. Send the constant sequence of maximal digits to the zero sequence.

Then $T$ is continuous. For every $x\in X$ and $n\ge 0$, the prefix value $N_n(x)=\sum_{i=0}^{n-1}x_i b^i$ satisfies

$$
N_n(Tx)\equiv N_n(x)+1\pmod{b^n}.
$$

The empty prefix has value zero.

## Depends on

- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Continuous map](../../../../Topology/topological-spaces/continuous-map.md)

## Expansion

Distinguish a carry out of the prefix from one that stops inside it. Check the carry convention against E.12.

## Sources

F. Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*, M2 lecture notes, Université Paris-Saclay, 2026–27, E.12, p. 65, for the digit convention.

The result is derived here.
