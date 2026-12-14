# Operator norms in residually finite-dimensional finitely presented C*-algebras are computable

Let $A$ be a universal unital C\*-algebra presented by finitely many $*$-generators, finitely many $*$-polynomial relations with rational complex coefficients, and explicit rational norm bounds on the generators. Given such a presentation promised to be residually finite-dimensional (finite-dimensional $*$-representations separate its elements), a $*$-polynomial $P$ with rational complex coefficients, and a positive rational error tolerance, one can compute a rational approximation to $\|P\|$ within that tolerance. Projection relations supply a norm bound of $1$ in the hypergraph case.

For a unital algebra, allowing the zero algebra with $1=0$, the norm of the unit is either $0$ or $1$. Under the residual finite-dimensionality promise, approximating it to less than $1/3$ distinguishes the two. This is not a decision procedure for whether the promise holds.

## Depends on

- [C*-algebra](../../cstar-foundations/cstar-algebra.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Quantifier elimination produces quantifier-free formulas](../../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/is-qf-qe.md)
- [Quantifier elimination preserves truth](../../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/holds-qe.md)

See Expansion for the upper-bound certificate.

## Expansion

Fritz, Netzer and Thom prove Theorem 1.5 for finitely presented residually finite-dimensional groups and explicitly say that the result and argument generalize to finitely presented $*$-algebras. For the bounded rational presentations here, the upper search enumerates finite positivity certificates for rational bounds $r>\|P\|$, based on sums of hermitian squares, the presentation relations and the generator bounds. The lower search runs through matrix sizes: the fixed-size norm tests for $P$ are semialgebraic in the real and imaginary entries and can be decided by real quantifier elimination. Finite-dimensional representations recover the whole norm under the residual finite-dimensionality promise, so the upper and lower bounds meet to any requested tolerance. The upper certificate and its completeness still need a standalone prerequisite (the Archimedean positivity argument of §2). This page does not extend the fixed-size feasibility test to an arbitrary infinite recursive set of relations.

## Sources

- Tobias Fritz, "Curious properties of free hypergraph C*-algebras", *Journal of Operator Theory* 83(2), 2020, pp. 423–445, <https://doi.org/10.7900/jot.2018oct18.2240>; read as arXiv:1808.09220v3, <https://arxiv.org/abs/1808.09220v3>: proofs of Theorems 3.4 and 3.5 in Section 3, citing its reference [20].
- Tobias Fritz, Tim Netzer and Andreas Thom, "Can you compute the operator norm?", *Proceedings of the American Mathematical Society* 142(12), 2014, pp. 4265–4276, <https://doi.org/10.1090/S0002-9939-2014-12170-8>; [arXiv:1207.0975](https://arxiv.org/abs/1207.0975), Lemma 2.1, Corollary 2.2, Theorem 1.5 and its proof, and the paragraph immediately following that proof.
