# Bounded Borel functions preserve commutation

Let $A$ be self-adjoint and $B$ bounded on a separable complex Hilbert space. If $B$ commutes with $A$ in the resolvent sense, then for every bounded complex Borel function $f$ on $\mathbb R$, the bounded spectral integral $f(A)$ satisfies $Bf(A)=f(A)B$ on the whole space.

## Depends on

- [Commutation with a conjugate resolvent pair](commutation-with-a-conjugate-resolvent-pair.md)
- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

- [Domain intertwining test for resolvent commutation](domain-intertwining-test-for-resolvent-commutation.md): transfers commutation to every resolvent point, including both members of a nonreal conjugate pair.
- [Uniform approximation by a resolvent coordinate](uniform-approximation-by-a-resolvent-coordinate.md): use a nonreal conjugate pair on the real line.
- [Contractive linear map of bounded spectral integration](../../spectral-measures-and-integrals/integral/spectral-integral-clm.md): uniform approximation transfers commutation from resolvent polynomials to continuous functions vanishing at infinity.
- [Smooth compactly supported functions are dense in $L^p$](../../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): for each $u$, approximate $f$ in $L^2(\mu_u+\mu_{Bu})$ so the same approximants converge on both vectors.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=148), 2nd ed., AMS Graduate Studies in Mathematics 157, §4.2, Lemma 4.5, (4.24) and its proof, p. 136; §3.1, bounded spectral integral and norm identity (3.16)–(3.21), p. 102.
- Pinned Mathlib: [IsSelfAdjoint.commute_cfc](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Commute.lean#L86-L89 "IsSelfAdjoint.commute_cfc") proves commutation for the continuous calculus of an algebra element, not the Borel calculus of a possibly unbounded Hilbert-space operator.
