# Goal boundedness with child and descendant is undecidable

Fix any one of the following database classes over an infinite alphabet: finite words, finite ranked trees, or finite unranked trees. No algorithm decides, given a connected linear monadic Datalog program using child and proper descendant, whether its designated unary goal is bounded on that class. Boundedness asks for one bound on goal proof-tree height that works for **every** input in the class.

## Proof sketch

Theorem 11 reduces the problem of arbitrarily long halting runs from the empty tape to **unboundedness**. The program produced for a machine has an unbounded goal exactly in the long-run case. A boundedness decider would therefore decide the machine problem with the answer reversed.

## Depends on

- [Data trees for monadic Datalog](data-trees-for-monadic-datalog.md)
- [Connected monadic Datalog and its linear fragment](connected-monadic-datalog-on-data-trees.md)
- [Goal boundedness on data trees](goal-boundedness-on-data-trees.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of arbitrarily long halting runs](arbitrarily-long-halting-runs.md)
- [From long halting runs to unbounded Datalog goals](long-run-reduction-to-unbounded-goals.md)

## Expansion

The machine problem and the encoding reduction are separate prerequisites. For the reduction it is the goal's depth, rather than the depth of every derived fact, that must be controlled.

## Sources

- Filip Mazowiecki, Joanna Ochremiak and Adam Witkowski, [*Eliminating Recursion from Monadic Datalog Programs on Trees*](https://doi.org/10.1007/978-3-662-48057-1_31), MFCS 2015, pp. 394–406. [Extended version, arXiv:1505.02444v1](https://arxiv.org/abs/1505.02444v1), §4, Theorem 11, with the reduction in Appendix C.1.
