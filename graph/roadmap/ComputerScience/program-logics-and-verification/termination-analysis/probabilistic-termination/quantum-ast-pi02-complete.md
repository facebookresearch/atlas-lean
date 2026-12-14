# Almost-sure termination of quantum while programs from a given state is Π⁰₂-complete

The set $\mathrm{AST}$ of codes of pairs $(C,\sigma)$ for which the Clifford+T while program $C$ terminates with probability one from the given well-formed state $\sigma$ is $\Pi^0_2$-complete under computable many-one reductions.

That is, the set belongs to $\Pi^0_2$ and for each $A\subseteq\mathbb N$ in $\Pi^0_2$ there is a total computable function $f:\mathbb N\to\mathbb N$ such that $x\in A$ if and only if $f(x)\in\mathrm{AST}$ for every $x$. Malformed codes are rejected.

## Depends on

- [Almost-sure termination problems for quantum while programs](quantum-ast-decision-problems.md)
- [The arithmetical class $\Pi_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Turing computable equals recursive](../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Finite-horizon tests for almost-sure quantum termination](quantum-ast-finite-horizon-test.md)
- [Universal classical halting reduces to quantum almost-sure termination](universal-halting-to-quantum-ast.md)
- [TOT is Π⁰₂-complete and FIN is Σ⁰₂-complete](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/tot-is-pi02-complete-and-fin-is-sigma02-complete.md)
- [Every partial recursive function is URM-computable](../../../../TheoryOfComputation/equivalence-of-models/partrec-to-urm.md)
- [The pairing function is computable](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/computable-pair.md)
- [The first projection of the pairing function is computable](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/computable-unpair-fst.md)
- [The second projection of the pairing function is computable](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/computable-unpair-snd.md)
- [Quantifier elimination preserves truth](../../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/holds-qe.md)
- [Quantifier elimination yields quantifier-free formulas](../../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/is-qf-qe.md)

## Sources

- Martin Avanzini, Georg Moser, Romain Péchoux and Simon Perdrix, *On the Hardness of Analyzing Quantum Programs Quantitatively*, [ESOP 2024, LNCS 14577](https://doi.org/10.1007/978-3-031-57267-8_2), §3, Definitions 5–6, Table 1 and Theorem 1, pp. 44–46, for the given-state problem and completeness; pp. 53–54, (7) and Proposition 1, for algebraic state conditions and quantifier elimination.
- Martin Avanzini, Georg Moser, Romain Péchoux and Simon Perdrix, *On the Hardness of Analyzing Quantum Programs Quantitatively*, [arXiv:2312.13657v1](https://arxiv.org/pdf/2312.13657v1) (2023), §§3.2–3.3, pp. 14–16, and Appendix B, pp. 30–31, Theorem 5, AST case.
