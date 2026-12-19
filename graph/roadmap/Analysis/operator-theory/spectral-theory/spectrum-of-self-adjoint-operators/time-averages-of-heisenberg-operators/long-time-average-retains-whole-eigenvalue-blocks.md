# Long-time average retains whole eigenvalue blocks

Let $A$ be self-adjoint on a separable complex Hilbert space $H$, and suppose $K$ is relatively compact with respect to $A$. For each eigenvalue $\lambda$ of $A$, write $P_\lambda=P_A(\{\lambda\})$ for the orthogonal projection onto its eigenspace. Then for $\psi\in D(A)$ the Heisenberg time average converges in norm:

$$\lim_{T\to\infty}\frac1T\int_0^T e^{itA}K e^{-itA}\psi\,dt=\sum_{\lambda\in\sigma_{\rm p}(A)}P_\lambda K P_\lambda\psi.$$

The sum is over distinct eigenvalues; $P_\lambda$ need not have rank one. If $K$ is bounded on $H$, the identity holds for every $\psi\in H$.

## Depends on

- [Compactness relative to a self-adjoint generator](compactness-relative-to-a-self-adjoint-generator.md)
- [An operator in the Heisenberg picture](an-operator-in-the-heisenberg-picture.md)
- [Projection-valued measures on a Hilbert space](../../spectral-measures-and-integrals/projection-valued-measures.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Mean-square decay on the continuous spectral subspace](mean-square-decay-on-the-continuous-spectral-subspace.md)
- [Shifted unitary time average at an eigenvalue](shifted-unitary-time-average-at-an-eigenvalue.md): first apply the shifted average to finite sums of eigenvectors, then use the uniform bound on the averages for bounded $K$. For $\psi\in D(A)$ write $\psi=R_A(z)\eta$, $\eta=(A-zI)\psi$, and apply the bounded result to $KR_A(z)$ and $\eta$.
- [Commutation of two bounded spectral integrals](../../spectral-measures-and-integrals/integral-representation/spectral-integral-commute.md): the resolvent commutes with $e^{-itA}$ and with $P_\lambda$. Moving it past those factors gives the desired average and $P_\lambda K P_\lambda\psi$ on its natural domain; it is not commuted through $K$.
- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): bound the norm of the integral on the continuous subspace by the integral of the norm.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): a vanishing mean square of the norm implies a vanishing mean of the norm.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=166), 2nd ed., AMS Graduate Studies in Mathematics 157, §5.2, Theorem 5.9, (5.23) and proof, p. 154; definition (5.21), p. 153.
