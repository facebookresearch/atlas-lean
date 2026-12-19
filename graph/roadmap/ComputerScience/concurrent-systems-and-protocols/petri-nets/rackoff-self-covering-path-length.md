# Rackoff's length bound for self-covering paths

There is a constant $c$ such that for every positive integer $n$ and every vector addition system $(v,A)$ of size at most $n$ and dimension $0<k<n$, the reachability set $R(v,A)$ is infinite if and only if there is a $k$-bounded self-covering path in $(v,A)$ of length at most

$$
2^{2^{c n \log n}}.
$$

Size sums the binary lengths of the components of $v$ and of all vectors in $A$, counting zero as one digit.
Length counts the vectors on the path, including the start $v$. All must be nonnegative, and the last must be at least an earlier one in every coordinate and larger in at least one.

## Depends on

- [Vector addition systems](vector-addition-systems.md)
- [Coordinate bounds and covering in vector addition systems](coordinate-bounds-and-covering.md)
- [Unbounded vector addition systems have self-covering paths](unbounded-vector-addition-systems-have-self-covering-paths.md)

## Proof depends on

- [Unbounded vector addition systems have self-covering paths](unbounded-vector-addition-systems-have-self-covering-paths.md)
- [Short self-covering paths with bounded coordinates](self-covering-paths-with-bounded-coordinates.md)
- [Self-covering with no constrained coordinates](self-covering-with-no-constrained-coordinates.md)

## Expansion

Give the induction step that bounds self-covering lengths as one more coordinate is constrained to stay nonnegative, uniformly over the choice of coordinates, from zero constrained coordinates up to $k$.

## Sources

- C. Rackoff, *The covering and boundedness problems for vector addition systems*, Theoretical Computer Science 6 (1978), §2, p. 224 (size), Definition 4.1 and Lemma 4.2, p. 226 (self-covering criterion), and proof of Theorem 4.8, p. 230 (length bound), <https://doi.org/10.1016/0304-3975(78)90036-1>.
