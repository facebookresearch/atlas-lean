# Having only infinite-dimensional representations is undecidable for free hypergraph C*-algebras

Some finite hypergraphs have quantum representations only in infinite-dimensional Hilbert spaces, and no algorithm decides, given a hypergraph, whether its free hypergraph C*-algebra is nonzero but has no finite-dimensional representation.

**Theorem (Fritz).** There are finite hypergraphs $H$ such that $C^*(H)$ is nonzero but has no finite-dimensional representation. Moreover, there is no algorithm to determine, for a given $H$, whether this is the case.

Here representations are unital on nonzero complex Hilbert spaces. So there are finite configurations of closed subspaces, pairwise orthogonal and spanning along prescribed subsets, that can be realized only in infinite-dimensional Hilbert spaces. Fritz (2020) leaves open whether the problem is semi-decidable.

## Proof sketch

Suppose an oracle decides whether $C^*(H)$ is nonzero with no finite-dimensional representation. On a yes answer, it is nonzero. On a no answer, it is either zero or has a finite-dimensional unital representation. Run two searches in parallel on this second branch. The first semidecides $C^*(H)=0$, as established with the nontriviality theorem. The second runs through positive matrix sizes and uses real quantifier elimination to test whether the defining projection and edge relations have a solution in complex matrices of that size. Those equations have rational coefficients in real and imaginary entries. A solution yields a unital representation of the algebra and implies nonzero. Exactly one search succeeds on this branch. Equivalently, in Fritz's norm argument, one finite-dimensional representation already witnesses the full norm of the unit, not the full norm of every polynomial. This would decide the zero-algebra problem, a contradiction. Hence the property is undecidable and in particular cannot be empty.

## Depends on

- [Free hypergraph C*-algebras](free-hypergraph-c-star-algebra.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Whether a free hypergraph C*-algebra is zero is undecidable](nontriviality-of-free-hypergraph-c-star-algebras.md)
- [Quantifier elimination produces quantifier-free formulas](../../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/is-qf-qe.md)
- [Quantifier elimination preserves truth](../../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/holds-qe.md)

## Sources

- Tobias Fritz, "Curious properties of free hypergraph C*-algebras", *Journal of Operator Theory* 83(2), 2020, pp. 423–445, <https://doi.org/10.7900/jot.2018oct18.2240>; read as arXiv:1808.09220v3, <https://arxiv.org/abs/1808.09220v3>: Theorem 3.5 and its proof, in the paragraph "Infinite-dimensional representations" of Section 3 of that version.
- Tobias Fritz, Tim Netzer and Andreas Thom, "Can you compute the operator norm?", *Proceedings of the American Mathematical Society* 142(12), 2014, pp. 4265–4276, <https://doi.org/10.1090/S0002-9939-2014-12170-8>; [arXiv:1207.0975](https://arxiv.org/abs/1207.0975), the fixed-matrix-size method in the proof of Theorem 1.5.
