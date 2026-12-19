# Undecidable properties of datalog programs

Decision problems about datalog programs, such as boundedness and nonemptiness, that are undecidable over particular classes of structures.

## Boundedness on data trees

- [Data trees for monadic Datalog](data-trees-for-monadic-datalog.md)
- [Connected monadic Datalog on data trees](connected-monadic-datalog-on-data-trees.md)
- [Goal boundedness on data trees](goal-boundedness-on-data-trees.md)
- [The long-halting-run property](long-halting-run-property.md)
- [Undecidability of arbitrarily long halting runs](arbitrarily-long-halting-runs.md)
- [Encoding a machine run on an ancestor path](run-encoding-on-an-ancestor-path.md)
- [Error queries for a machine-run encoding](error-queries-for-run-encodings.md)
- [From long halting runs to unbounded Datalog goals](long-run-reduction-to-unbounded-goals.md)
- [Goal boundedness with child and descendant is undecidable](undecidable-goal-boundedness-with-descendant.md)

Removing the descendant axis changes the answer. For connected monadic programs using only child, goal boundedness is equivalent to definability by a connected child-only union of conjunctive queries (UCQ); deciding boundedness is in PSPACE on words and in 2EXPTIME on ranked trees. These are upper bounds for boundedness, not completeness claims.

With descendant available, equivalence to a UCQ no longer suffices. In Example 10 the program uses descendant to look for an $a$ and recursion along child edges to look for a $b$. Its goal agrees with the UCQ testing for a proper descendant labeled $a$ or $b$, but finding $b$ recursively can take arbitrarily long. The example uses the interpretation of descendant as the transitive closure of child.

Containment is a separate question: is the program's unary answer included in the given UCQ's answer on every input? For linear programs and UCQs with child and descendant this is undecidable on ranked and unranked trees; the authors obtain Proposition 4 from the containment proofs in their reference [17]. For their child-only counterparts the problem is EXPSPACE-complete on unranked trees.

Source: Filip Mazowiecki, Joanna Ochremiak and Adam Witkowski, [*Eliminating Recursion from Monadic Datalog Programs on Trees*](https://doi.org/10.1007/978-3-662-48057-1_31), MFCS 2015, pp. 394–406. Numbering of the [extended version, arXiv:1505.02444v1](https://arxiv.org/abs/1505.02444v1): §3, Proposition 4 and Theorem 6 (containment); §4, Proposition 9 and Example 10 (UCQ equivalence), Theorems 11–13 (boundedness); Appendix C.1 (the undecidability reduction).

## Nonemptiness

- [Datalog nonemptiness over an infinite successor structure is undecidable](nonemptiness-over-infinite-successor-structure.md)
