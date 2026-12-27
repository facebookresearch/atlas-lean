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

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../spectral-theory/spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md)
- [Operators determined by square-integrable kernels](../../integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md)
- [Compact operators are norm limits of finite-rank operators](exists-tendsto-finite-rank-approx.md)

## Expansion

A good expansion links:

- A page stating that the scalar spectral measure of a vector orthogonal to every eigenvector of $A$ has no atoms.
- A page stating that a compact operator maps every orthonormal sequence to a sequence tending to $0$ in norm.
- A page stating that, for compact $K$, the sum $\sum_{\lambda\in\sigma_{\mathrm p}(A)}P_\lambda KP_\lambda$ converges in operator norm, with norm at most $\|K\|$.
- A page stating that $t\mapsto U(t)^*KU(t)$ is continuous for the operator norm when $K$ is compact.
- A page stating that, for the rank-one operator $\theta_{u,v}x=\langle v,x\rangle u$, the squared Hilbert–Schmidt norm of $\frac1T\int_0^TU(t)^*\theta_{u,v}U(t)\,dt$ tends, as $T\to\infty$, to the measure, under the product of the scalar spectral measures $\mu_u$ and $\mu_v$ of $A$, of the diagonal $\{\lambda=\lambda'\}$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=166), AMS Graduate Studies in Mathematics 157 (2014), §5.2, (5.21)–(5.23), Theorem 5.9, printed pp. 153–154, for the setting: the Heisenberg conjugation $U(t)^*KU(t)=e^{itA}Ke^{-itA}$ and its time averages. The main result is derived here.
