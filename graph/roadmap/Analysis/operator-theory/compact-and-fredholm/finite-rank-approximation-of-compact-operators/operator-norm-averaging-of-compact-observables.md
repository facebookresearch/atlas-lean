# Operator-norm convergence of Heisenberg averages for compact operators

Let $A$ be self-adjoint on a separable complex Hilbert space, $U(t)=e^{-itA}$ and $P_\lambda$ the orthogonal projection onto the eigenspace at $\lambda$. If $K$ is compact, then

$$
\lim_{T\to\infty}\left\|\frac1T\int_0^T U(t)^* K U(t)\,dt-\sum_{\lambda\in\sigma_{\mathrm p}(A)} P_\lambda K P_\lambda\right\|_{\rm op}=0.
$$

The integrand is continuous in $t$ for the operator norm and the integral is taken in that norm. The sum is over distinct eigenvalues and converges in operator norm; it is zero on the continuous spectral subspace, the orthogonal complement of all eigenvectors of $A$.

## Depends on

- [An operator in the Heisenberg picture](../../spectral-theory/spectrum-of-self-adjoint-operators/time-averages-of-heisenberg-operators/an-operator-in-the-heisenberg-picture.md)
- [Projection-valued measures on a Hilbert space](../../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [The unitary exponential of a self-adjoint operator](../../spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)

## Proof depends on

- [For a self-adjoint operator on a separable Hilbert space and a compact operator $K$, the eigenspace blocks $\sum_\lambda P_\lambda KP_\lambda$ converge in operator norm to an operator of norm at most $\|K\|$](eigenspace-pinching-of-a-compact-operator.md), for the norm convergence and norm bound of the eigenspace sum.
- [For a self-adjoint operator on a separable Hilbert space and a compact operator $K$, the Heisenberg conjugate $U(t)^*KU(t)$ depends continuously on $t$ in operator norm](norm-continuity-of-heisenberg-conjugates-of-a-compact-operator.md), for the operator-norm integrals.
- [The squared Hilbert–Schmidt norm of the time average of the Heisenberg conjugates of a rank-one operator tends to the product spectral mass of the diagonal](hilbert-schmidt-norm-of-averaged-rank-one-conjugates.md), for the Hilbert–Schmidt norms of the averages of rank-one operators.
- [For a self-adjoint operator, a vector orthogonal to every eigenvector has a scalar spectral measure without atoms](vectors-orthogonal-to-all-eigenvectors-have-atom-free-spectral-measures.md), for the vanishing of the sum on the continuous spectral subspace.
- [Long-time average retains whole eigenvalue blocks](../../spectral-theory/spectrum-of-self-adjoint-operators/time-averages-of-heisenberg-operators/long-time-average-retains-whole-eigenvalue-blocks.md), for the strong limit of the averages.
- [Compactness relative to a self-adjoint generator](../../spectral-theory/spectrum-of-self-adjoint-operators/time-averages-of-heisenberg-operators/compactness-relative-to-a-self-adjoint-generator.md) and [Finite-rank operators are compact](../../spectral-theory/spectrum-of-finite-rank-operators/is-compact-operator-of-finite-dimensiona.md), for rank-one operators being compact relative to $A$.
- [Radon–Riesz characterization of norm convergence](../../../hilbert-spaces/radon-riesz-property/tendsto-iff-tendsto-inner-and-tendsto-no.md), in the Hilbert space of Hilbert–Schmidt operators and along sequences $T_n\to\infty$, for norm convergence from weak convergence and convergence of norms.
- [Hilbert–Schmidt operator on ℓ²](../hilbert-schmidt-operators/hs-operator.md) and [Operator norm is at most the Hilbert–Schmidt norm](../hilbert-schmidt-operators/norm-hs-operator-le.md), through orthonormal coordinates, for the Hilbert space of Hilbert–Schmidt operators and its norm dominating the operator norm.
- [Hilbert–Schmidt norm of the truncation error tends to zero](../hilbert-schmidt-operators/tendsto-hs-norm-sq-sub-hs-trunc.md), through orthonormal coordinates, for the density of finite-rank operators in the Hilbert–Schmidt norm.
- [Parseval’s identity for a Hilbert basis](../../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md), for the coordinate calculations and the rank-one pairing.
- [Singular expansion of a finite-rank operator on a complex Hilbert space](strong-convergence-after-a-compact-factor/finite-rank-singular-expansion.md), for passing from rank-one to finite-rank operators.
- [Compact operators are norm limits of finite-rank operators](exists-tendsto-finite-rank-approx.md), for reducing to finite-rank operators.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md), for the bound on the average of a compact error.

## Expansion

- Settle the four lemma pages linked first under `## Proof depends on`; they are own results whose derivations are given with the change that adds them.
- Check the setting against [Teschl, *Mathematical Methods in Quantum Mechanics*][teschl2014mathematical], §5.2, (5.21)–(5.23), Theorem 5.9, printed pp. 153–154.

[teschl2014mathematical]: https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=166

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=166), AMS Graduate Studies in Mathematics 157 (2014), §5.2, (5.21)–(5.23), Theorem 5.9, printed pp. 153–154, for the setting: the Heisenberg conjugation $U(t)^*KU(t)=e^{itA}Ke^{-itA}$ and its time averages. The main result is derived here.
