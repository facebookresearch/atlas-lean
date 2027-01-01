# Strong resolvent limits of unitary and heat evolutions

Let $A_n$ and $A$ be self-adjoint operators on a complex separable Hilbert space; more generally $A_n$ may act on closed subspaces with orthogonal projections $P_n\to I$ strongly. Use $P_n=I$ in the common-space case. Assume $(A_n-iI)^{-1}P_n\to(A-iI)^{-1}$ strongly. For every fixed real $t$,

$$e^{itA_n}P_n\longrightarrow e^{itA}\quad\text{strongly}.$$

If $A$ and all the $A_n$ are bounded below by a single real number $c$, then for every fixed $t\ge0$ one also has $e^{-tA_n}P_n\to e^{-tA}$ strongly. This concerns fixed times; it does not assert uniform convergence in time or in operator norm.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [The unitary exponential of a self-adjoint operator](../unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)
- [Lower bound for a symmetric Hilbert-space operator](../unitary-evolution-and-product-formulas/lower-bound-of-a-symmetric-operator.md)
- [Strong convergence of bounded operators](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/strong-convergence-of-operators.md)
- [Strong resolvent convergence on subspaces](../../spectrum-of-self-adjoint-operators/spectral-projections-at-continuity-points/strong-resolvent-convergence-on-subspaces.md)

## Proof depends on

- [Strong limits of bounded continuous functions of the operators](../../spectrum-of-self-adjoint-operators/spectral-projections-at-continuity-points/strong-limits-of-bounded-continuous-functions.md)
- [Zero extension for strong resolvent limits of functional calculi](zero-extension-for-strong-resolvent-limits-of-functional-calculi.md)

## Expansion

Apply the [zero-extension lemma](zero-extension-for-strong-resolvent-limits-of-functional-calculi.md) with $f(\lambda)=e^{it\lambda}$ on $\mathbb R$ for fixed real $t$. Under the common lower bound $c$, apply it with $f(\lambda)=e^{-t\lambda}$ on $[\min\{c,0\},\infty)$ for fixed $t\ge 0$. At $t=0$ the embedded identity is $P_n$. These are the two specializations in Teschl’s Corollary 6.33, (6.50)–(6.51). The only remaining readiness requirement is the proof of the linked [common-space calculus theorem](../../spectrum-of-self-adjoint-operators/spectral-projections-at-continuity-points/strong-limits-of-bounded-continuous-functions.md): strong resolvent convergence must imply strong convergence for every bounded continuous multiplier. The zero-extension lemma transfers that result to subspaces; no further prerequisite is needed for either exponential.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=192), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.6, Corollary 6.33, (6.50)–(6.51), p. 180, with the subspace convention at (6.49), p. 179.
