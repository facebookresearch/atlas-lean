# Finite-horizon tests for almost-sure quantum termination

For a well-formed quantum while program $C$ and initial state $\sigma$, the mass $t_n(C,\sigma)$ terminated within $n\in\mathbb N$ reduction steps is a uniformly computable real algebraic number. For a **positive** real algebraic tolerance $\varepsilon$, the comparison $t_n(C,\sigma)\ge 1-\varepsilon$ is decidable on the binary codes by a multi-stack Turing machine. Moreover,

$$
(C,\sigma)\in\mathrm{AST}
\quad\Longleftrightarrow\quad
\forall\varepsilon\in\overline{\mathbb Q}\cap(0,\infty)\;
\exists n\in\mathbb N,\quad t_n(C,\sigma)\ge 1-\varepsilon .
$$

Here $\overline{\mathbb Q}$ denotes the field of complex algebraic numbers. The horizon may depend on the tolerance and on the input state.

## Depends on

- [Almost-sure termination problems for quantum while programs](quantum-ast-decision-problems.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Turing computable equals recursive](../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md)

## Proof depends on

- [A quantum reduction round preserves finite algebraic subdistributions](quantum-reduction-algebraic-closure.md)

## Sources

- Martin Avanzini, Georg Moser, Romain Péchoux and Simon Perdrix, *On the Hardness of Analyzing Quantum Programs Quantitatively*, [ESOP 2024, LNCS 14577](https://doi.org/10.1007/978-3-031-57267-8_2), §3, pp. 42–43 and 46, for algebraic arithmetic and computability of the bounded terminal distribution.
- Martin Avanzini, Georg Moser, Romain Péchoux and Simon Perdrix, *On the Hardness of Analyzing Quantum Programs Quantitatively*, [arXiv:2312.13657v1](https://arxiv.org/pdf/2312.13657v1) (2023), §3.3, p. 16, and Appendix B, Theorem 5, p. 31, AST membership argument.
- Joël Ouaknine and James Worrell, *Positivity Problems for Low-Order Linear Recurrence Sequences*, [arXiv:1307.2779v2](https://arxiv.org/pdf/1307.2779v2) (2013), §3, PDF p. 4, around (3.2), for the polynomial and isolating disc representation and exact arithmetic. [SODA proceedings edition](https://doi.org/10.1137/1.9781611973402.27) (not read; unverified).
