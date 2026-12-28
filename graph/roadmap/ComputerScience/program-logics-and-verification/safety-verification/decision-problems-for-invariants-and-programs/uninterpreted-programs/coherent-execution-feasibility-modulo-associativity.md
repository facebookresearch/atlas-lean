# Feasibility of a coherent execution modulo associativity is undecidable

Fix a binary symbol $f$ and the single associativity axiom $\mathcal A_f$. The input is a finite execution $\rho$ over a finite variable set and a signature containing $f$, with the promise that $\rho$ is coherent modulo $\mathcal A_f$.

**Theorem (Mathur, Madhusudan and Viswanathan).** No algorithm decides on these inputs whether there exists a nonempty $\mathcal A_f$-model in which all the assumptions along $\rho$ hold. The input is one word of assignments and assumptions, possibly empty, not a program generating a language of words.

**Coding convention.** Use a fixed primitive recursive encoding into natural numbers with primitive recursive decoding. Index the finitely many variables, and list the symbols with their arities, reserving binary function index zero for $f$. Encode the word as a list of tagged instructions with indexed operands. The number of variables is not bounded in advance. A decision procedure means a multi-stack machine deciding a predicate of codes that agrees with feasibility on every promised input. Answers on other codes are unrestricted.

## Depends on

- [Uninterpreted programs and their verification problem](uninterpreted-programs-and-their-verification.md)
- [Verification of uninterpreted programs modulo axioms](verification-modulo-axioms.md)
- [The associativity axiom for one function symbol](associativity-axiom.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Derivability from some fixed finite set of semigroup equations is undecidable](../../../../../Logic/modal-logic/undecidable-modal-logics/products-of-modal-logics/logics-between-the-commutator-of-s5-and-s5n/undecidable-derivability-from-semigroup-relations.md)
- [Derivability using the associative law is truth in all semigroups](../../../../../Logic/modal-logic/undecidable-modal-logics/products-of-modal-logics/logics-between-the-commutator-of-s5-and-s5n/derivability-is-truth-in-all-semigroups.md)

## Expansion

Appendix C.1 uses the word problem for semigroups. The premises are equations $u_i=v_i$ between nonempty words over finitely many generators. The question is whether every assignment satisfying the premises in a semigroup also satisfies $u_0=v_0$. The two proof links give the fixed-presentation version in terms of derivability and its semantic interpretation.

The intended reduction computes products with $f$, assumes the premises and tests the query by assuming $u_0\ne v_0$. A full expansion needs a sourced construction giving a coherent execution on **both** answers, infeasible exactly for a positive answer. In particular, the early-assume check at the last test must account for the initial terms of overwritten variables, not just the products retained in Figure 6.

## Sources

- Umang Mathur, P. Madhusudan and Mahesh Viswanathan, [*What’s Decidable About Program Verification Modulo Axioms?*](https://doi.org/10.1007/978-3-030-45237-7_10), TACAS 2020, Part II, LNCS 12079, pp. 158–177: §§3.2–3.3 and Definition 2 (execution, feasibility and coherence), §6.1, Theorem 7, p. 171 (undecidability).
- Umang Mathur, P. Madhusudan and Mahesh Viswanathan, [*What’s Decidable About Program Verification Modulo Axioms?*](https://arxiv.org/abs/1910.10889v2), arXiv:1910.10889v2 (2019): §6.1, Theorem 8, p. 17; Appendix C.1, Figure 6 and Theorem 12, pp. 36–38 (semigroup problem and proposed reduction).
- Bjorn Poonen, [*Undecidable problems: a sampler*](https://arxiv.org/abs/1204.0299v2), arXiv:1204.0299v2 (2014), §6.2, p. 8 (undecidability for a fixed finite semigroup presentation, credited there to Post and Markov).
