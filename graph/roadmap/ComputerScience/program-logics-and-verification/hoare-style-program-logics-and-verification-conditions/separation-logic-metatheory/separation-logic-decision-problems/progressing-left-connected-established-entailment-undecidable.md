# Progressing, left-connected and established entailment is undecidable

Let the record size be $\kappa = 2$. An entailment problem $\phi \vdash_{\mathcal{R}} \psi$ consists of a quantifier-free
formula $\phi$, a formula $\psi$ and a set of inductive definitions $\mathcal{R}$; it is valid if
$\phi \models_{\mathcal{R}} \psi$, and it is progressing, left-connected or established in the sense of
[Progressing, connected and established entailment problems](progressing-connected-established-entailment.md).

**Theorem.** The following problem is undecidable: given a progressing, left-connected and established entailment problem
$\phi \vdash_{\mathcal{R}} \psi$, decide whether it is valid.

Here progress and establishment are required of the rules on which either side depends, and connectivity only of those on
which $\phi$ depends. So the requirement of connectivity on the right cannot be dropped from the decidable class of
progressing, connected and left-established problems.

## Remarks

The source's claims beyond the statement above. Citing earlier work of the same authors, the report records that dropping
establishment also makes entailment undecidable, even with progress and connectivity on both sides (Echenim, Iosif and Peltier,
report version, Table 1).

## Depends on

- [Progressing, connected and established entailment problems](progressing-connected-established-entailment.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Entailment problem of a binary Greibach grammar](entailment-problem-of-a-greibach-grammar.md),
  for the reduction, which sends a grammar in Greibach normal form to its entailment problem
- [The entailment problem of a binary Greibach grammar is progressing, left-connected and established](greibach-grammar-entailment-is-left-connected.md)
- [The entailment problem of a binary Greibach grammar is valid exactly when every nonempty word is generated](greibach-grammar-entailment-validity.md)
- [Whether a binary grammar generates every nonempty word is undecidable](../../../../../TheoryOfComputation/undecidable-problems/undecidable-problems-for-context-free-grammars/binary-universality-on-nonempty-words.md)
- [Greibach normal form of an encoded grammar is computable](../../../../../TheoryOfComputation/decision-procedures/computable-reduction-of-context-free-grammars/computable-greibach-normal-form.md),
  for the passage from an arbitrary binary grammar to one in Greibach normal form with the same nonempty words
- [Multi-stack decidable predicates are exactly the computable predicates](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md),
  for undecidability along a computable reduction

## Sources

- Mnacho Echenim, Radu Iosif and Nicolas Peltier, "Unifying Decidable Entailments in Separation Logic with Inductive
  Definitions", in *Automated Deduction – CADE 28*, Lecture Notes in Computer Science 12699, pp. 183–199, Springer, 2021,
  <https://doi.org/10.1007/978-3-030-79876-5_11>; arXiv:2012.14361v2, <https://arxiv.org/abs/2012.14361v2> (the report version): Theorem 6 and its proof, and Table 1, of that
  version.
