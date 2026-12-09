# Highly recursive graphs

A recursive graph $G=(V,E)$ is *highly recursive* if every vertex has finite degree and a single computable function, on input $v\in V$, returns a code for the entire finite set of neighbors of $v$. An adjacency test answers whether one proposed neighbor belongs to the set; the neighborhood function must return the whole set and halt.

In a highly recursive index for $G$, one program decides vertex membership and a second total program supplies finite-set codes. In Gasarch's index convention, two distinct vertices are adjacent when each occurs in the other's coded set.

## Depends on

- [Recursive graphs](recursive-graphs.md)
- [Turing computable equals recursive](../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md)

## Proof depends on

## Sources

- W. Gasarch, [A survey of recursive combinatorics](https://www.cs.umd.edu/~gasarch/papers/rcombsur.pdf), *Handbook of Recursive Mathematics*, vol. 2 (1998), §5.1, Definitions 5.5 and 5.8 (neighborhood function and index), p. 31 of the author's copy.
