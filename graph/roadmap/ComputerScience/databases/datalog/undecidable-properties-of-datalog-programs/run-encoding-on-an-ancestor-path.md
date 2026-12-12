# Encoding a machine run on an ancestor path

Mazowiecki, Ochremiak and Witkowski encode successive configurations of a single-tape Turing machine as a word on a path from a node **upward** to the root of a data tree. The encoding starts with `START`, separates configurations by `#`, and ends with `END`. Following parents fixes a single path even in a branching tree.

A tape position occupies four consecutive nodes, in the order $R,N,C,T$ along the encoding. Their labels give the current row identifier, the next row identifier, the column identifier, and the tape symbol tagged by a bit indicating whether the head is there. The identifiers are compared for equality. The transition checks inspect three adjacent positions in one configuration and the matching position in the next. At a row boundary the construction checks whether the next row has the same length or is longer by one tape position, according to the head movement.

## Depends on

- [Data trees for monadic Datalog](data-trees-for-monadic-datalog.md)
- [Empty-tape halting runs in the machine model](long-halting-run-property.md)

## Proof depends on

None (encoding convention).

## Expansion

Separate the layout of a tape position from the tests for a transition and for a change of row. The four fields specify the representation, not a sufficient test for a valid computation.

## Sources

- Filip Mazowiecki, Joanna Ochremiak and Adam Witkowski, [*Eliminating Recursion from Monadic Datalog Programs on Trees*](https://doi.org/10.1007/978-3-662-48057-1_31), MFCS 2015, pp. 394–406. [Extended version, arXiv:1505.02444v1](https://arxiv.org/abs/1505.02444v1), Appendix C.1, the run encoding and the transition, row-boundary and final-row rules in the proof of Theorem 11.
