# Effectively propositional axioms

An effectively propositional (EPR) axiom is a first-order sentence of the form

$$
\exists x_1\cdots\exists x_k\,\forall y_1\cdots\forall y_m.\ \psi,
$$

where $k,m\geq 0$ and $\psi$ is a quantifier-free Boolean combination of equalities and relation atoms. Its terms are variables and constants only. Either quantifier block may be empty, including both for a ground sentence.

In verification modulo EPR axioms this syntactic restriction applies to the axioms, not to assignments in the program.

**Input convention.** Represent the finite axiom set by a list, possibly empty. Order and repetitions do not matter.

## Depends on

- [Verification of uninterpreted programs modulo axioms](verification-modulo-axioms.md)

## Proof depends on

None.

## Sources

- Umang Mathur, P. Madhusudan and Mahesh Viswanathan, [*What’s Decidable About Program Verification Modulo Axioms?*](https://doi.org/10.1007/978-3-030-45237-7_10), TACAS 2020, Part II, LNCS 12079, pp. 158–177: §§3.1 and 3.3 (program signature and axiom sets), §5.1, p. 167 (EPR syntax).
- Umang Mathur, P. Madhusudan and Mahesh Viswanathan, [*What’s Decidable About Program Verification Modulo Axioms?*](https://arxiv.org/abs/1910.10889v2), arXiv:1910.10889v2 (2019): Appendix B.1, Figures 4–5, pp. 29–30 (functions in the program and universal axioms with equality).
- Yotam M. Y. Feldman, Oded Padon, Neil Immerman, Mooly Sagiv and Sharon Shoham, [*Bounded Quantifier Instantiation for Checking Inductive Invariants*](https://arxiv.org/abs/1710.08668v3), *Logical Methods in Computer Science* 15(3), 2019, read as arXiv:1710.08668v3, §2.1, pp. 18:4–18:5 (relational vocabulary, constants, equality and quantifier prefix).
