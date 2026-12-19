# Short self-covering paths with bounded coordinates

There is a constant $c$ such that the following holds for every finite addition set $A \subseteq \mathbb{Z}^k$ of binary size $n>1$ and dimension $1 \le k \le n$.
Let $v \in \mathbb{Z}^k$ and let $i,r$ be integers with $0 \le i \le k$ and $r>1$.
If $(v,A)$ has an $(i,r)$-bounded self-covering path, it has one of length at most $r^{n^c}$, counting the start.

The bound $0 \le w(j)<r$ applies to every vector $w$ along the path for $1 \le j \le i$ only.
Self-covering compares all $k$ coordinates: the last vector dominates an earlier one componentwise and differs from it.

## Depends on

- [Vector addition systems](vector-addition-systems.md)
- [Coordinate bounds and covering in vector addition systems](coordinate-bounds-and-covering.md)
- [Unbounded vector addition systems have self-covering paths](unbounded-vector-addition-systems-have-self-covering-paths.md)

## Proof depends on

- [Small nonnegative solutions of integer inequalities](small-solutions-of-integer-inequalities.md)

## Expansion

Separate the removal and reinsertion of loops in the projection to the first $i$ coordinates.

## Sources

- C. Rackoff, *The covering and boundedness problems for vector addition systems*, Theoretical Computer Science 6 (1978), Definitions 3.1 and 4.1, pp. 224–226, and Lemma 4.5 with its proof, pp. 227–229, <https://doi.org/10.1016/0304-3975(78)90036-1>.
