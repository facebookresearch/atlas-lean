# The Post correspondence construction in the global calculus

Carbone, Grohmann, Hildebrandt and López study model checking for recursive choreographies: given a well-typed choreography $C$, a state $\sigma$ and a global-logic formula $\phi$, does $C \models_\sigma \phi$ hold? Their construction starts with a binary [Post correspondence instance](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md). One parallel component writes a tile index; the other reads the index to choose which two words to append. A formula observes the two words stored at participant $A$.

- [The index-writing choreography](index-writer.md)
- [The word-appending choreography](word-appender.md)
- [The initial configuration](initial-configuration.md)
- [The equal nonempty words formula](equal-nonempty-words-formula.md)

The authors state in Theorem 4.3 that the global logic is undecidable on the global calculus with recursion. In Remark 4.4 they conjecture that removing variables and retaining communication would make the logic decidable. Section 5 studies a different restriction: it removes recursion rather than variables. Theorems 5.5, 5.7 and 5.8 there concern soundness, completeness and termination of a proof system for that fragment.

## Sources

- Marco Carbone, Davide Grohmann, Thomas T. Hildebrandt and Hugo A. López, [“A Logic for Choreographies”](https://doi.org/10.4204/EPTCS.69.3), *EPTCS* 69 (2011), 29–43. Assumption 2.5 (p. 34), Definitions 4.1–4.2, Theorem 4.3 and Remark 4.4 (pp. 37–38); Section 5 (pp. 39–42). [Open text](https://arxiv.org/pdf/1110.4159v1).
