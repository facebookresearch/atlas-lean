# Existential termination of a restricted chase knowledge base is RE-complete

The input is a knowledge base $(\Sigma,D)$: a finite set $\Sigma$ of existential rules and a finite database $D$ of facts without nulls. Constants may occur in the rules. A rule may have an empty body, but its head must contain at least one atom.

**Theorem.** The set of such pairs for which some fair restricted chase sequence from $D$ with $\Sigma$ is finite is recursively enumerable and complete for the recursively enumerable sets under computable many-one reductions. Both parts of the pair are input to the same recognition problem.

A finite sequence must end with no active trigger: every match of a rule body then extends to a match of its head. This includes the sequence with no steps if $D$ already satisfies every rule.

## Depends on

- [Restricted chase sequences and their termination](restricted-chase-sequences.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)
- [m-complete for the recursively enumerable sets](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-complete.md)

## Proof depends on

- [Every recognizable predicate many-one reduces to the halting set](../../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, [*Restricted Chase Termination: You Want More than Fairness*](https://arxiv.org/pdf/2505.16551v1), Proceedings of the ACM on Management of Data 3(2), 2025, article 109, §2, Definition 3 and the termination classes (p. 109:3), Table 1 (Restricted, KB, Sometimes) and §3 (pp. 109:5–109:6).
