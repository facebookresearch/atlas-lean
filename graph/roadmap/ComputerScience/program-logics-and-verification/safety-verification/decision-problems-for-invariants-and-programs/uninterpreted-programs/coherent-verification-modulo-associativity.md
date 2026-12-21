# Coherent program verification modulo associativity is undecidable

Fix a binary function symbol $f$ and let $\mathcal A_f$ consist only of its associativity axiom. Given a program $s$ coherent modulo $\mathcal A_f$ and a postcondition $\varphi$, it is undecidable whether $s$ satisfies $\varphi$ modulo $\mathcal A_f$.

For every nonempty $\mathcal A_f$-model, the postcondition must hold after every complete execution of $s$ feasible in that model. It is a Boolean combination of variable equalities and relation atoms on variables. Coherence is promised, not tested.

**Coding convention.** Fix a primitive recursive encoding by natural numbers with primitive recursive decoding. Include the finite variable list and symbol tables with arities, with $f$ at binary index zero. Use tagged syntax trees with indexed operands for $s$ and $\varphi$. Undecidability excludes any predicate decidable by a multi-stack machine that gives the right answer on every promised input.

For the contrast without axioms, see the proof sketch in [Verification of uninterpreted programs is undecidable](verification-of-uninterpreted-programs.md).

## Depends on

- [Uninterpreted programs and their verification problem](uninterpreted-programs-and-their-verification.md)
- [Verification of uninterpreted programs modulo axioms](verification-modulo-axioms.md)
- [The associativity axiom for one function symbol](associativity-axiom.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Feasibility of a coherent execution modulo associativity is undecidable](coherent-execution-feasibility-modulo-associativity.md)

## Sources

- Umang Mathur, P. Madhusudan and Mahesh Viswanathan, [*What’s Decidable About Program Verification Modulo Axioms?*](https://doi.org/10.1007/978-3-030-45237-7_10), TACAS 2020, Part II, LNCS 12079, pp. 158–177: §1, pp. 159 and 161 (contrast and verification result), §§3.4 and 4.2, Definitions 1–3 (problem and promise), §6.1, text preceding Theorem 7 and Theorem 7, p. 171 (consequence of single-execution undecidability).
- Umang Mathur, P. Madhusudan and Mahesh Viswanathan, [*What’s Decidable About Program Verification Modulo Axioms?*](https://arxiv.org/abs/1910.10889v2), arXiv:1910.10889v2 (2019): §4.3, Theorem 1, p. 12 (empty theory), and §6.1, Theorem 8 and preceding paragraph, p. 17 (associativity).
