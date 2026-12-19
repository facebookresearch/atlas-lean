# Fixed-localizer mean-norm decay on the continuous subspace

**Lemma (Teschl, §5.2, proof of Theorem 5.8, p. 153).** Let $A$ be self-adjoint on a separable complex Hilbert space $H$, let $U(t)=e^{-itA}$ for $t\in\mathbb{R}$, and let $K:H\to H$ be a bounded linear operator such that $K(A-iI)^{-1}$ is compact, where $I$ is the identity on $H$. If $\psi\in H$ is orthogonal to every eigenvector of $A$, then

$$\lim_{T\to\infty}\frac{1}{T}\int_0^T\|KU(t)\psi\|\,dt=0.$$

**Proof.** For $T>0$, apply Cauchy–Schwarz to the function $t\mapsto\|KU(t)\psi\|$ and the constant function $1$ on $[0,T]$ with normalized Lebesgue measure:

$$0\le\frac{1}{T}\int_0^T\|KU(t)\psi\|\,dt\le\left(\frac{1}{T}\int_0^T\|KU(t)\psi\|^2\,dt\right)^{1/2}.$$

Since $\psi$ lies in the continuous spectral subspace, [Mean-square decay on the continuous spectral subspace](../../../spectral-theory/spectrum-of-self-adjoint-operators/time-averages-of-heisenberg-operators/mean-square-decay-on-the-continuous-spectral-subspace.md) (Teschl, §5.2, Theorem 5.7, first limit in (5.18), p. 152) gives, for the fixed operator $K$,

$$\lim_{T\to\infty}\frac{1}{T}\int_0^T\|KU(t)\psi\|^2\,dt=0.$$

The upper bound therefore tends to zero, so the mean norm tends to zero by the squeeze theorem.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md)
- [The unitary exponential of a self-adjoint operator](../../../spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)

## Proof depends on

- [Mean-square decay on the continuous spectral subspace](../../../spectral-theory/spectrum-of-self-adjoint-operators/time-averages-of-heisenberg-operators/mean-square-decay-on-the-continuous-spectral-subspace.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=164), 2nd ed., AMS Graduate Studies in Mathematics 157, §5.2, Theorem 5.7, first limit in (5.18), p. 152, and opening paragraph of the proof of Theorem 5.8, p. 153; separability convention in §1.2, p. 48.
