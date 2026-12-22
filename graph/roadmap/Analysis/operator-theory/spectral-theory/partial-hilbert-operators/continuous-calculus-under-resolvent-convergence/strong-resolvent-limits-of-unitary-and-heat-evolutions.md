# Strong resolvent limits of unitary and heat evolutions

Let $A_n$ and $A$ be self-adjoint operators on a complex separable Hilbert space; more generally $A_n$ may act on closed subspaces with orthogonal projections $P_n\to I$ strongly. Use $P_n=I$ in the common-space case. Assume $(A_n-iI)^{-1}P_n\to(A-iI)^{-1}$ strongly. For every fixed real $t$,

$$e^{itA_n}P_n\longrightarrow e^{itA}\quad\text{strongly}.$$

If $A$ and all the $A_n$ are bounded below by a single real number $c$, then for every fixed $t\ge0$ one also has $e^{-tA_n}P_n\to e^{-tA}$ strongly. This concerns fixed times; it does not assert uniform convergence in time or in operator norm.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [The unitary exponential of a self-adjoint operator](../unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)
- [Lower bound for a symmetric Hilbert-space operator](../unitary-evolution-and-product-formulas/lower-bound-of-a-symmetric-operator.md)
- [Strong convergence of bounded operators](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/strong-convergence-of-operators.md)

## Expansion

Attach the strong-resolvent clause of Theorem 6.31 (pp. 179–180): under strong resolvent convergence, with the subspace convention of (6.49), $f(A_n)P_n\to f(A)$ strongly for every bounded continuous $f$ on the spectral set. For the unitary evolution use $f(\lambda)=e^{it\lambda}$; for heat evolution use $e^{-t\lambda}$ on the common spectral half-line $[c,\infty)$, bounded by $e^{-tc}$. At time zero the embedded identity is $P_n$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=192), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.6, Corollary 6.33, (6.50)–(6.51), p. 180, with the subspace convention at (6.49), p. 179.
