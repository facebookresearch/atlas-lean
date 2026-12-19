# Mean-square decay after relative compact localization

**Theorem (Teschl, §5.2, Theorem 5.7, first limit in (5.18), p. 152).** Let $A$ be self-adjoint on a separable complex Hilbert space $H$, let $D(A)$ be its domain, and let $I$ be the identity on $H$. For $t\in\mathbb R$, write $U(t)=e^{-itA}$. Define the continuous subspace $H_{\mathrm c}$ to be the orthogonal complement of the closed span of the eigenvectors of $A$. Suppose $K$ is a bounded operator on $H$ and $K(A-iI)^{-1}$ is compact. Then for every $c\in H_{\mathrm c}$,

$$\lim_{T\to\infty}\frac{1}{T}\int_0^T\|KU(t)c\|^2\,dt=0.$$

**Proof.** Let $E$ be the spectral resolution of $A$. For $f\in H$, define the finite complex measure $\mu_f(B)=\langle f,E(B)c\rangle$ for Borel sets $B\subseteq\mathbb R$. It has no atoms: $E(\{\lambda\})$ projects onto the eigenspace at $\lambda$, so $E(\{\lambda\})c=0$ for every $\lambda\in\mathbb R$. By (5.12), $\langle f,U(t)c\rangle$ is the Fourier integral of $\mu_f$ with kernel $e^{-itx}$ at the spectral variable $x$.

For $T>0$ and $s\in\mathbb R$, put $F_T(s)=T^{-1}\int_0^T e^{-its}\,dt$. Multiplying the Fourier integral by its conjugate and applying Fubini gives

$$\frac{1}{T}\int_0^T|\langle f,U(t)c\rangle|^2\,dt=\int_{\mathbb R}\int_{\mathbb R} F_T(x-y)\,d\mu_f(x)\,d\overline{\mu_f}(y),$$

where $\overline{\mu_f}$ is the conjugate measure. The integrand is bounded by one and converges to the indicator of the diagonal $x=y$. The diagonal has zero measure for the product of the total variation measures, because each singleton has zero total variation. Dominated convergence gives a zero limit. This is the atomless case of the calculation in Theorem 5.5, pp. 150–151.

For finite-rank $K$, expand $KU(t)c$ in an orthonormal basis of the range of $K$. If $v$ is a basis vector and $K^*$ denotes the Hilbert-space adjoint of $K$, the coefficient is $\langle K^*v,U(t)c\rangle$. The squared norm is a finite sum of squared coefficients, whose time averages tend to zero by the preceding calculation. Unitarity bounds the error from finite-rank approximation in operator norm uniformly in $t$, giving the result for compact operators.

For $c\in D(A)\cap H_{\mathrm c}$, the vector $(A-iI)c$ also belongs to $H_{\mathrm c}$, since that subspace reduces $A$. The resolvent commutes with $U(t)$, so the compact-operator case applies to $K(A-iI)^{-1}$ acting on the orbit of $(A-iI)c$. Finally, $D(A)\cap H_{\mathrm c}$ is dense in $H_{\mathrm c}$ because the orthogonal projection onto that reducing subspace preserves $D(A)$. Boundedness of $K$ and unitarity of $U(t)$ make the error from approximating $c$ by these domain vectors uniform in $t$ (§5.2, proof of Theorem 5.7, p. 152).

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md)
- [The unitary exponential of a self-adjoint operator](../../../spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)
- [Is Compact Operator iff mem topological Closure finite Rank Submodule](../../../../not-yet-classified/finite-rank-closure/is-compact-operator-iff-mem-topological.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=164), 2nd ed., AMS Graduate Studies in Mathematics 157, §5.2, Theorem 5.7 and its proof, first limit in (5.18), p. 152; (5.12), Theorem 5.5 and its application to continuous spectral measures, pp. 150–151; separability convention in §1.2, p. 48.
