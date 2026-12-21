
# The spectral radius equation has at most one positive root

In the [Markov multiplicative process with reset](markov-multiplicative-process-with-reset.md):

1. $z \mapsto \rho(A(z))$ is convex on $\mathcal I$, and $\rho(A(0)) \le 1$;
2. under Assumption 1, $\rho(A(0)) < 1$, and the equation $\rho(A(z)) = 1$ has at most one positive solution and at most one negative solution in $\mathcal I$;
3. under Assumption 1, if $\psi_{n n'}(z) < \infty$ for all $z > 0$ and all $n, n'$, and $\mathbb P(G_{n n'} > 1) > 0$ for some $n, n'$ with $\pi_{n n'} \upsilon_{n n'} > 0$, then the equation has exactly one positive solution, which lies in the interior of $\mathcal I$.

## Depends on

- [Markov multiplicative process with reset](markov-multiplicative-process-with-reset.md)

## Proof depends on

- [The spectral radius of a matrix of moment generating functions is convex](../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/the-spectral-radius-of-a-matrix-of-moment-generating-functions-is-convex.md): a proof prerequisite, for item 1.
- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius.md): a proof prerequisite, for item 2.

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- [the convexity of the spectral radius](../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/the-spectral-radius-of-a-matrix-of-moment-generating-functions-is-convex.md) is applied to the entries $\pi\upsilon\psi(z)$, which are nonnegative multiples of moment generating functions finite on $\mathcal I$ (proof obligation);
- $\rho(A(0)) < 1$ is derived from the Perron–Frobenius theorem for the irreducible substochastic matrix $\Pi \circ \Upsilon$, which has a row with sum below one (proof obligation);
- item 3 is derived from continuity and divergence of $\rho(A(z))$ (proof obligation).

## Sources
- B. K. Beare and A. A. Toda, "Determination of Pareto exponents in economic models driven by Markov multiplicative processes", *Econometrica* 90(4):1811–1833, 2022, <https://doi.org/10.3982/ECTA17984> (version read: the typeset journal article): Section 4, Propositions 1 and 2, and their proofs in Appendix A. The single-type case is proved on [the single-type exponent page](the-single-type-exponent-equation.md).
