# Norm calculus for functions with a common limit at infinity

Let $A$ and $A_n$ be self-adjoint on a complex separable Hilbert space $H$, not necessarily with the same domains. Write $R_T(i)=(T-iI)^{-1}$ and let $K$ be the closure in $\mathbb R$ of the union of all their spectra, including the spectrum of $A$. If $\|R_{A_n}(i)-R_A(i)\|\to0$ and $f:K\to\mathbb C$ is continuous with a common finite limit along the unbounded ends of $K$, then

$$\|f(A_n)-f(A)\|\longrightarrow0.$$

Equivalently for the condition on $f$, it is continuous on the one-point compactification when $K$ is unbounded. For compact $K$ there is no extra condition. The limit at infinity need not be zero.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)

## Proof depends on

- [Stone–Weierstrass theorem for star subalgebras](../../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md): the continuous coordinate $r(\lambda)=(\lambda-i)^{-1}$ is injective on $K$ and takes the additional value zero at infinity. Constants and polynomials in $r,\bar r$ therefore uniformly approximate functions continuous on this compactification.
- [The operator norm is submultiplicative](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md): operator-norm convergence is preserved by taking adjoints and by multiplying norm-convergent factors, so it passes to every polynomial in the resolvent and its adjoint.
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md): in a spectral multiplication representation the norm of the operator error from a scalar approximation is bounded by the supremum error on $K$, uniformly over $n$ and for the limit operator.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=191), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.6, (6.49) and Theorem 6.31, norm-resolvent part and its Stone–Weierstrass argument, p. 179; compare §4.2, Lemma 4.4, (4.20), pp. 135–136, for the resolvent coordinate. The test function here is taken on the closed spectral envelope, hence restricts to the common spectral set in the theorem.
