# Coherent program verification modulo EPR axioms is undecidable

**Theorem (Mathur, Madhusudan and Viswanathan).** The input consists of a finite set $\mathcal A$ of EPR axioms, a program $s$ promised coherent modulo $\mathcal A$ and a postcondition $\varphi$ built from equalities between variables and relation atoms on variables by negation and disjunction. It is undecidable whether $s$ satisfies $\varphi$ modulo $\mathcal A$.

The axioms vary with the input. In each nonempty $\mathcal A$-model, the postcondition must hold at the end of every complete execution feasible in that model. A model with no feasible complete execution supplies no counterexample.

**Coding convention.** Fix a primitive recursive coding by natural numbers with primitive recursive decoding. Include the finite variable list and symbol tables with arities, the axiom list, program and postcondition, using tagged syntax trees with indexed names. No predicate decidable by a multi-stack machine agrees with verification on all promised codes. No answer is prescribed outside the promise.

## Remarks

The source's claims beyond the statement above. Satisfiability of EPR sentences is decidable, and consequently so is feasibility of a single execution modulo EPR axioms (TACAS 2020, §5.1, p. 167). The source states both as known, citing other work, and proves neither.

## Depends on

- [Uninterpreted programs and their verification problem](uninterpreted-programs-and-their-verification.md)
- [Verification of uninterpreted programs modulo axioms](verification-modulo-axioms.md)
- [Effectively propositional axioms](effectively-propositional-axioms.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)

## Expansion

Appendix B.1 starts from the Post correspondence problem. A loop chooses pairs of words and builds the two concatenations. Relations label positions and relate the two strings; the intended correspondence is between a nonempty solution and a violation of the postcondition.

An expansion needs a sourced reduction that verifies coherence for every execution, including prefixes where letter constraints become inconsistent after terms have been dropped. It must also establish that a countermodel gives equal lengths as well as matching letters, without presupposing distinct values for different position terms.

## Sources

- Umang Mathur, P. Madhusudan and Mahesh Viswanathan, [*What’s Decidable About Program Verification Modulo Axioms?*](https://doi.org/10.1007/978-3-030-45237-7_10), TACAS 2020, Part II, LNCS 12079, pp. 158–177: §§3.4 and 4.2, Definitions 1–3 (correctness and promise), §5.1, Theorem 1, p. 167 (undecidability).
- Umang Mathur, P. Madhusudan and Mahesh Viswanathan, [*What’s Decidable About Program Verification Modulo Axioms?*](https://arxiv.org/abs/1910.10889v2), arXiv:1910.10889v2 (2019): §5.1, Theorem 2, p. 13; Appendix B.1, pp. 28–32, especially Figures 4–5 (inputs and proposed reduction).
