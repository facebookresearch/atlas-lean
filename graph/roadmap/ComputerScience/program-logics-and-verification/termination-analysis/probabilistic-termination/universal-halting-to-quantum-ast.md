# Universal classical halting reduces to quantum almost-sure termination

Let $P$ range over the classical fragment of the quantum while language, without gates or measurements. Write $\mathrm{UH}$ for the codes of such programs that halt on every well-typed store. Fix an effective enumeration $(s_i)_{i\in\mathbb N}$ of all stores for $P$, uniform in $P$ and allowing repetitions.

There are total computable many-one reductions from $\mathrm{UH}$ to both $\mathrm{AST}$ and $\mathrm{UAST}$. On a classical program the two reductions use the same program $C_P$: draw a geometric trial count with success probability $1/2$, store the count minus one in a fresh variable $i$, initialize the variables of $P$ to $s_i$ and run $P$. Thus the sampling law is $\Pr(i=j)=2^{-(j+1)}$ for $j\in\mathbb N$. For any well-formed initial state $\sigma$ of $C_P$,

$$
P\in\mathrm{UH}
\quad\Longleftrightarrow\quad (C_P,\sigma)\in\mathrm{AST}
\quad\Longleftrightarrow\quad C_P\in\mathrm{UAST} .
$$

For AST use a fixed initial state for the output variables (all classical values zero and the all-zero basis state); for UAST return only $C_P$. On invalid classical codes return a fixed no-instance of the appropriate problem, using a loop with true guard and skip body.

## Depends on

- [Almost-sure termination problems for quantum while programs](quantum-ast-decision-problems.md)
- [Turing computable equals recursive](../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Geometric number of trials](../../../../Probability/distributions/discrete/geometric-distribution/geometric-trials-pmf.md)

## Proof depends on

- [Arbitrarily long geometric durations](../../../../Probability/distributions/discrete/geometric-distribution/geometric-trials-pmf-pos.md)
- [Normalization of the geometric law](../../../../Probability/distributions/discrete/geometric-distribution/has-sum-geometric-trials-pmf.md)
- [Unitary evolution and elementary gates](../../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md)
- [Positive-operator-valued measurements and the Born rule](../../../../QuantumInformation/quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Sources

- Martin Avanzini, Georg Moser, Romain Péchoux and Simon Perdrix, *On the Hardness of Analyzing Quantum Programs Quantitatively*, [ESOP 2024, LNCS 14577](https://doi.org/10.1007/978-3-031-57267-8_2), §2, Fig. 2 and pp. 35–39, for the classical fragment, qubit initialization and measurement; §3, pp. 45–46, for reductions and Theorem 1.
- Martin Avanzini, Georg Moser, Romain Péchoux and Simon Perdrix, *On the Hardness of Analyzing Quantum Programs Quantitatively*, [arXiv:2312.13657v1](https://arxiv.org/pdf/2312.13657v1) (2023), Appendix B.1, pp. 30–31, for universal halting, the geometric sampler and store initialization; Theorem 5, p. 31, for both reductions.
