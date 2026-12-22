# Well-formed Clifford+T initial states are effectively enumerable

For a Clifford+T while program $C$ in a finite ambient context containing all its variables, the well-formed initial states admit a total computable enumeration $(\sigma_{C,i})_{i\in\mathbb N}$, with repetitions allowed. More precisely, one procedure takes the finite description of $C$, the ambient context, and an index $i$, and returns an exact code for $\sigma_{C,i}$. Every well-formed initial state in that context is represented by at least one output. If no ambient context is specified, the procedure uses the context consisting of the variables occurring in $C$.

## Depends on

- [Reduction semantics of the Clifford+T while language](clifford-t-while-semantics.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- Martin Avanzini, Georg Moser, Romain Péchoux and Simon Perdrix, "On the Hardness of Analyzing Quantum Programs Quantitatively", ESOP 2024, doi:10.1007/978-3-031-57267-8_2, arXiv:2312.13657v1, Section 3.1, algebraic state restriction; Section 3.2, Definition 6, p. 14; Appendix B, Theorem 6, universal membership argument, p. 32; Section 5.2, Proposition 1, p. 24, and Appendix D, algebraic state admissibility, pp. 38–40.
