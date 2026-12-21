# Consistency of frugal answer set programs is semi-decidable but undecidable

For normal programs with function symbols that have only finite answer sets, consistency is semi-decidable, and it is already $\Sigma^0_1$-hard for programs that are frugal and have only finitely many answer sets.

**Theorem.**

1. Consistency of frugal programs is in $\Sigma^0_1$: there is a procedure that, given a frugal finite normal program with function symbols, halts exactly when the program has an [answer set](answer-sets-of-normal-programs.md).
2. Consistency is $\Sigma^0_1$-hard already for programs that are both frugal and non-proliferous.

## Depends on

- [Answer sets of normal programs with function symbols](answer-sets-of-normal-programs.md)
- [The arithmetical class $\Sigma_n$](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Halting is undecidable](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Expansion

- Prove that it is decidable whether a given finite set of ground atoms is an answer set of a given finite normal program with function symbols (used without proof in Gerlach, Carral and Hecher, proof of Theorem 4).
- Prove that from a Turing machine $M$ and an input word $w$ one can compute a frugal and non-proliferous normal program that has a single finite answer set if $M$ halts on $w$ and no answer set otherwise (stated without proof in Gerlach, Carral and Hecher, proof of Theorem 5 and Appendix C.1).

## Sources

- Lukas Gerlach, David Carral and Markus Hecher, "Finite Groundings for ASP with Functions: A Journey through Consistency", in *Proceedings of the Thirty-Third International Joint Conference on Artificial Intelligence (IJCAI 2024)*, 2024, pp. 3386–3394, <https://doi.org/10.24963/ijcai.2024/375>; read as arXiv:2405.15794v1, <https://arxiv.org/abs/2405.15794v1>: Theorems 4 and 5 in Section 4.2 ("Consistency becomes (only) Semi-Decidable"), in the numbering of that version.
