# From long halting runs to unbounded Datalog goals

The reduction of Mazowiecki, Ochremiak and Witkowski assigns to a single-tape Turing machine $M$ a connected linear monadic Datalog program $P_M$ using child and proper descendant. Its goal is unbounded if and only if $M$ has arbitrarily long runs starting on an empty tape and ending in the halting state. The reduction applies over words and over ranked or unranked data trees.

## Proof sketch

The recursive program $P$ follows an encoding of a run from a node toward the root, checking successive configurations. The error program $Q$ tests for errors in the encoding. Two rules give $P_M$ its goal: $P_M(x)\leftarrow P(x)$ and $P_M(x)\leftarrow Q(x)$. On a correct encoding of a halting run, Appendix C.1 describes the computation reaching the root in a number of steps proportional to the encoding length. On erroneous encodings the argument uses a bound for the **goal**, not for saturation of the auxiliary predicates.

## Remarks

The source's claims beyond the statement above. On an encoding error, Appendix C.1 says the program will hold “for every node of the tree in just 3 steps of the computation.” The [error-query page](error-queries-for-run-encodings.md) records the root case that still needs justification for this stronger claim.

## Depends on

- [Connected linear monadic Datalog on data trees](connected-monadic-datalog-on-data-trees.md)
- [Goal boundedness on data trees](goal-boundedness-on-data-trees.md)
- [The long-halting-run property](long-halting-run-property.md)

## Proof depends on

- [Encoding a machine run on an ancestor path](run-encoding-on-an-ancestor-path.md)
- [Error queries for a machine-run encoding](error-queries-for-run-encodings.md)

## Expansion

Separate the correctness and length bound on run encodings from the bound on the goal on other inputs. An argument about the error rules must use proper descent as specified, not its reflexive closure.

## Sources

- Filip Mazowiecki, Joanna Ochremiak and Adam Witkowski, [*Eliminating Recursion from Monadic Datalog Programs on Trees*](https://doi.org/10.1007/978-3-662-48057-1_31), MFCS 2015, pp. 394–406. [Extended version, arXiv:1505.02444v1](https://arxiv.org/abs/1505.02444v1), §4, Theorem 11, and Appendix C.1, especially the two goal rules and the concluding paragraph.
