# Operator-norm convergence of Heisenberg averages for compact operators

Let $A$ be self-adjoint on a separable complex Hilbert space, $U(t)=e^{-itA}$ and $P_\lambda$ the orthogonal projection onto the eigenspace at $\lambda$. If $K$ is compact, then

$$
\lim_{T\to\infty}\left\|\frac1T\int_0^T U(t)^* K U(t)\,dt-\sum_{\lambda\in\sigma_{\mathrm p}(A)} P_\lambda K P_\lambda\right\|_{\rm op}=0.
$$

The integrand is continuous in $t$ for the operator norm and the integral is taken in that norm. The sum is over distinct eigenvalues and converges in operator norm; it is zero on the continuous spectral subspace, the orthogonal complement of all eigenvectors of $A$.

## Depends on

- [Projection-valued measures on a Hilbert space](../../spectral-theory/projection-valued-measures.md)
- [The unitary exponential of a self-adjoint operator](../../spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../spectral-theory/separable-unbounded-spectral-multiplication.md)
- [Operators determined by square-integrable kernels](../../integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md)
- [Compact operators are norm limits of finite-rank operators](exists-tendsto-finite-rank-approx.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=166), AMS Graduate Studies in Mathematics 157 (2014), §5.2, (5.21)–(5.23), Theorem 5.9, printed pp. 153–154, for the setting: the Heisenberg conjugation $U(t)^*KU(t)=e^{itA}Ke^{-itA}$ and its time averages. The main result is derived here.
