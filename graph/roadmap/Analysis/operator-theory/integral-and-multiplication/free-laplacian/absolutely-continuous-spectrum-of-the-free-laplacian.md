# Absolutely continuous spectrum of the free Laplacian

Let $n \ge 1$ and let $H_0 = -\Delta$ on $H^2(\mathbb R^n) \subset L^2(\mathbb R^n)$ be the [self-adjoint](self-adjointness-of-the-free-laplacian.md) negative Laplacian with its [spectral resolution](../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md). For every $\psi \in L^2(\mathbb R^n)$, the scalar spectral measure $\mu_\psi$ of $H_0$ is purely [absolutely continuous](../../spectral-theory/spectrum-of-self-adjoint-operators/spectral-subspaces-of-the-three-measure-types.md) with respect to [Lebesgue measure](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md) on $\mathbb R$ and has density

$$d\mu_\psi(\lambda) = \chi_{[0, \infty)}(\lambda)\, \frac{1}{2} \lambda^{n/2 - 1} \left(\int_{S^{n-1}} |\widehat\psi(\sqrt{\lambda}\, \omega)|^2\, d^{n-1}\omega\right) d\lambda,$$

where $d^{n-1}\omega$ is surface measure on $S^{n-1}$ (counting measure on $\{\pm1\}$ when $n=1$).

In particular, the spectrum of $H_0$ is purely absolutely continuous and equals $[0, \infty)$: $\sigma(H_0) = \sigma_{\mathrm{ac}}(H_0) = [0, \infty)$ and $\sigma_{\mathrm{sc}}(H_0) = \sigma_{\mathrm{pp}}(H_0) = \emptyset$.

## Depends on

- [Self-adjointness of the free Laplacian](self-adjointness-of-the-free-laplacian.md)
- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Absolutely continuous, singular continuous and pure point spectral subspaces](../../spectral-theory/spectrum-of-self-adjoint-operators/spectral-subspaces-of-the-three-measure-types.md)

## Proof depends on

- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md)
- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Recognizing a finite-measure Borel transform](../../../complex-analysis/geometric-function-theory/holomorphic-self-maps-of-the-upper-half-plane/imaginary-axis-growth-and-representing-measures/recognizing-a-finite-measure-borel-transform.md)

## Expansion

- Prove that for every $\psi \in L^2(\mathbb R^n)$ and every $z \in \mathbb C \setminus \mathbb R$, $\langle \psi, (H_0 - z)^{-1}\psi \rangle = \int_{\mathbb R^n} (|\xi|^2 - z)^{-1} |\widehat\psi(\xi)|^2\, d\xi$ (Teschl, 2014, Section 7.3, proof of Theorem 7.17, p. 198).
- Prove that for every $\psi \in L^2(\mathbb R^n)$ and every $z \in \mathbb C \setminus \mathbb R$, $\int_{\mathbb R^n} (|\xi|^2 - z)^{-1} |\widehat\psi(\xi)|^2\, d\xi = \int_{\mathbb R} (\lambda - z)^{-1}\, d\mu_\psi(\lambda)$ with $d\mu_\psi$ as stated (Teschl, 2014, Section 7.3, proof of Theorem 7.17, Equation (7.34), p. 198).
- Prove that a finite Borel measure $\mu$ on $\mathbb R$ is uniquely determined by its [Borel transform](../../../complex-analysis/geometric-function-theory/holomorphic-self-maps-of-the-upper-half-plane/imaginary-axis-growth-and-representing-measures/recognizing-a-finite-measure-borel-transform.md) $F(z) = \int_{\mathbb R} (\lambda - z)^{-1}\, d\mu(\lambda)$ on $\mathbb C \setminus \mathbb R$ (Teschl, 2014, Section 3.4, Theorems 3.22 and 3.23, pp. 123–124).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, Section 7.3, Theorem 7.17, Equations (7.33)–(7.34), p. 198.
- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., online edition posted with the permission of the AMS (PDF of 13 March 2018), read (SHA-256 ee2cfd1c9fdc41ef5a585ef8e9657dc632f92b557aeb9c052afe5164a02a2917).
