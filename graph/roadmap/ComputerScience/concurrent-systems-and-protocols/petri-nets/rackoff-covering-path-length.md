# Rackoff's length bound for covering paths

There is a constant $c$ with the following property. Let $1 \le k \le n$ be integers, let $A \subseteq \mathbb{Z}^k$ be a finite addition set and let $t \in \mathbb{N}^k$.
The size of $A$ and the size of $t$ are each at most $n$. The size of a vector sums the binary lengths of its components, counting zero as one digit. The size of $A$ sums these sizes over its members.

For every start $v \in \mathbb{Z}^k$, the target $t$ belongs to the coverability set $C(v,A)$ if and only if there is a $k$-bounded, $k$-covering path for $t$ in $(v,A)$ of length at most

$$
2^{2^{c n \log n}}.
$$

The bound counts vectors, including $v$, and is independent of the size of $v$.

## Depends on

- [Vector addition systems](vector-addition-systems.md)
- [Coordinate bounds and covering in vector addition systems](coordinate-bounds-and-covering.md)

## Proof depends on

- [Covering with no constrained coordinates](covering-with-no-constrained-coordinates.md)

## Expansion

Give the induction step that bounds covering lengths as one more coordinate is constrained, uniformly over the choice of coordinates.

## Sources

- C. Rackoff, *The covering and boundedness problems for vector addition systems*, Theoretical Computer Science 6 (1978), §2 and opening of §3, p. 224 (sizes and uniformity in the start), p. 225 (characterization for integer starts), and proof of Theorem 3.5, p. 226 (length bound), <https://doi.org/10.1016/0304-3975(78)90036-1>.
