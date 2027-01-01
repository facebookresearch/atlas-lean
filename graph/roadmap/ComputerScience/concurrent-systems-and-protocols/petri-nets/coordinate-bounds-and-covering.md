# Coordinate bounds and covering in vector addition systems

Fix a dimension $k \ge 1$, a target $t \in \mathbb{N}^k$ and an integer $0 \le i \le k$.
For $w \in \mathbb{Z}^k$, being *$i$-bounded* means that $w(j) \ge 0$ for $1 \le j \le i$.
For a positive integer $r$, being *$(i,r)$-bounded* means that $0 \le w(j) < r$ for those same coordinates.

A sequence $w_1,\ldots,w_m$ in $\mathbb{Z}^k$ with $m \ge 1$ has either bound if every vector in it has that bound.
It is *$i$-covering* for $t$ if $w_m(j) \ge t(j)$ for $1 \le j \le i$.
For $i=0$ none of these tests restricts any coordinate.
A path in a vector addition system has length $m$ when the sequence lists $m$ vectors, including the start.

## Depends on

- [Vector addition systems](vector-addition-systems.md)

## Sources

- C. Rackoff, *The covering and boundedness problems for vector addition systems*, Theoretical Computer Science 6 (1978), Definition 2.1, p. 224 (path length), and Definition 3.1, pp. 224–225 (coordinate tests), <https://doi.org/10.1016/0304-3975(78)90036-1>.
