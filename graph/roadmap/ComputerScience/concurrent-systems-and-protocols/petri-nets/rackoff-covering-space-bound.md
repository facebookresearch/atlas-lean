# Rackoff's space bound for covering

There is a constant $c$ such that a deterministic algorithm decides in space $2^{c n \log n}$ whether a target $t \in \mathbb{N}^k$ belongs to the coverability set $C(v,A)$ of a vector addition system $(v,A)$ of dimension $k \ge 1$.
That is, it tests whether a reachable vector dominates $t$ componentwise.

Here $n$ is the size of the input: the sum of the binary lengths of the components of the start $v \in \mathbb{Z}^k$, of the vectors of the finite addition set $A \subseteq \mathbb{Z}^k$ and of the target $t$, where zero has length one. The algorithm reads the input as a binary word: the start, the members of $A$ and then the target, each component written in binary after a sign symbol, with one marker symbol between components and another between vectors, and each of these six symbols coded by a fixed block of three bits.

## Depends on

- [Vector addition systems](vector-addition-systems.md)
- [Deterministic space classes on multi-tape machines](../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/dspace.md)

## Proof depends on

- [Rackoff's length bound for covering paths](rackoff-covering-path-length.md)
- [Savitch's decision procedure for measurable storage bounds](../../../TheoryOfComputation/complexity-classes/savitch-measurable-storage-decision.md)

## Sources

- C. Rackoff, *The covering and boundedness problems for vector addition systems*, Theoretical Computer Science 6 (1978), §2, p. 224 (input), and Theorem 3.5 and proof, p. 226 (space), <https://doi.org/10.1016/0304-3975(78)90036-1>.
