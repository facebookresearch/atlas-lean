# Residual finite-dimensionality of free hypergraph C*-algebras is undecidable

No algorithm decides, given a finite hypergraph, whether its free hypergraph C*-algebra is residually finite-dimensional, that is, whether its finite-dimensional representations separate its elements.

**Theorem (Fritz).** There is no algorithm to determine, for a given finite hypergraph $H$, whether $C^*(H)$ is residually finite-dimensional.

Here a C\*-algebra is residually finite-dimensional if for every nonzero element there is a finite-dimensional representation that does not annihilate it. Fritz shows that the Connes embedding problem has a positive answer exactly when one particular free hypergraph C\*-algebra, that of Figure 2 of the source, is residually finite-dimensional (Proposition 2.13). So if [the Connes embedding conjecture fails](../../../../QuantumInformation/quantum-foundations/tsirelson-problem-and-connes-embedding/negation-of-the-connes-embedding-conjecture.md), that algebra is not residually finite-dimensional. Fritz (2020) leaves open whether residual finite-dimensionality of $C^*(H)$ is semi-decidable.

## Proof sketch

The zero algebra is residually finite-dimensional vacuously: it has no nonzero element to separate. A negative answer from an alleged residual finite-dimensionality decider therefore certifies nonzero. On a positive answer, apply the norm algorithm to the finite rational hypergraph presentation with generators bounded by $1$. Approximating the norm of its unit to within $1/3$ distinguishes zero from one. This would decide the zero-algebra problem, contradicting Theorem 3.1.

## Remarks

**The source's version.** Fritz, Proposition 2.13: "The Connes Embedding Problem has a positive answer if and only if the free hypergraph C*-algebra associated to Figure 2 is residually finite-dimensional." (italics not reproduced).

## Depends on

- [Free hypergraph C*-algebras](free-hypergraph-c-star-algebra.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

- [Operator norms in residually finite-dimensional finitely presented C*-algebras are computable](operator-norms-in-residually-finite-dimensional-c-star-algebras-are-computable.md)

## Proof depends on

- [Whether a free hypergraph C*-algebra is zero is undecidable](nontriviality-of-free-hypergraph-c-star-algebras.md)

## Sources

- Tobias Fritz, "Curious properties of free hypergraph C*-algebras", *Journal of Operator Theory* 83(2), 2020, pp. 423–445, <https://doi.org/10.7900/jot.2018oct18.2240>; read as arXiv:1808.09220v3, <https://arxiv.org/abs/1808.09220v3>: Theorem 3.4 and its proof, in the paragraph "Residual finite-dimensionality" of Section 3, and Proposition 2.13 (the Connes embedding problem and the algebra of Figure 2), of that version.
- Tobias Fritz, Tim Netzer and Andreas Thom, "Can you compute the operator norm?", *Proceedings of the American Mathematical Society* 142(12), 2014, pp. 4265–4276, <https://doi.org/10.1090/S0002-9939-2014-12170-8> (cited after the paper above, for the norm algorithm; on its own page).
