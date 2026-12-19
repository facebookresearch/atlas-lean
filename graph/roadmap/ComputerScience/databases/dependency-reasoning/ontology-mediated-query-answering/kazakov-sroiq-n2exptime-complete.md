# Kazakov: SROIQ satisfiability is N2EXPTIME-complete

Consistency of ontologies in the description logic SROIQ, the logic underlying OWL 2 DL, is N2EXPTIME-complete; complex role inclusions cause an exponential blow-up, so hardness holds already for ROIF with linear regular role hierarchies.

**Theorem (Kazakov, 2008).** $\mathcal{SROIQ}$ ontologies consist of general concept inclusions, assertions, and a *regular* RBox: role inclusion axioms $R_1 \circ \dots \circ R_n \sqsubseteq R$ that are $\prec$-regular for a strict order $\prec$ on roles (each axiom has one of the forms $R \circ R \sqsubseteq R$, $\mathrm{Inv}(R) \sqsubseteq R$, $S_1 \circ \dots \circ S_n \sqsubseteq R$, $R \circ S_1 \circ \dots \circ S_n \sqsubseteq R$ or $S_1 \circ \dots \circ S_n \circ R \sqsubseteq R$ with all $S_i \prec R$), together with nominals, inverse roles, and qualified number restrictions only on *simple* roles (roles with no complex role inclusion below them). Then:

1. (Theorem 11) satisfiability and finite satisfiability of $\mathcal{SROIQ}$ ontologies are in $\mathsf{N2EXPTIME}$;
2. (Theorem 9) satisfiability is $\mathsf{N2EXPTIME}$-hard already for the fragment $\mathcal{ROIF}$ (nominals, inverse roles and functional roles) with linear regular RBoxes, and $2\mathsf{EXPTIME}$-hard for the fragment $\mathcal{R}$ ($\mathcal{ALC}$ with regular role inclusion axioms).

Consequently ontology consistency and concept satisfiability are $\mathsf{N2EXPTIME}$-complete, while entailment problems such as concept subsumption and axiom entailment, which reduce to and from unsatisfiability, are $\mathsf{coN2EXPTIME}$-complete. No matching lower bound for finite satisfiability is claimed here.

## Expansion

The upper bound first eliminates assertions, the universal role and other syntactic sugar, then uses, for every role $R$, a nondeterministic finite automaton for the regular language of role chains implied to be contained in $R$ by the RBox; these automata can be exponentially large, which is the source of the extra exponential. Every value restriction $A \sqsubseteq \forall R.B$ is replaced by axioms propagating fresh concepts along the automaton's transitions, giving in exponential time an ontology without complex role inclusions that preserves satisfiability and finite satisfiability; this ontology is translated into the two-variable fragment with counting $C^2$, whose satisfiability and finite satisfiability are in $\mathsf{NEXPTIME}$, so the total is $\mathsf{N2EXPTIME}$. The lower bounds use linear regular role inclusions to connect elements at doubly exponential distance: for $\mathcal R$ an exponential-space alternating computation is simulated, and with nominals, inverses and functionality a domino tiling of a $2^{2^n} \times 2^{2^n}$ grid is enforced.

Key unstated prerequisites needed before this node is ready for formalization:

- Regular RBoxes, simple roles and the automata for the role-chain languages of a regular RBox.
- The automata-based elimination of complex role inclusions and the translation into the two-variable fragment with counting.
- Domino problems on doubly exponential grids and the polarity of reductions between satisfiability and entailment.

## Depends on

- [ALC satisfiability with general TBoxes is EXPTIME-complete](../../../../Logic/modal-logic/description-logics/alc-with-general-tboxes/alc-general-tbox-satisfiability-exptime-complete.md)

## Proof depends on

- [ALC satisfiability with general TBoxes is EXPTIME-complete](../../../../Logic/modal-logic/description-logics/alc-with-general-tboxes/alc-general-tbox-satisfiability-exptime-complete.md)
- [The complexity class NEXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nexp.md)

## Sources

- Y. Kazakov, "RIQ and SROIQ are harder than SHOIQ", Proceedings of the 11th International Conference on Principles of Knowledge Representation and Reasoning (KR 2008), AAAI Press, pp. 274–284, [https://cdn.aaai.org/KR/2008/KR08-027.pdf](https://cdn.aaai.org/KR/2008/KR08-027.pdf) (Theorem 9 (lower bounds) and Theorem 11 (upper bound)).
