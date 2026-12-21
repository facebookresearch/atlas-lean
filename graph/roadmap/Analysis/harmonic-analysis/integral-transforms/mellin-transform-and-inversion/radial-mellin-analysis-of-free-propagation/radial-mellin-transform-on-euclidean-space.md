# Radial Mellin transform on Euclidean space

Write $x=r\omega$, $r>0$, $\omega\in S^{n-1}$ in $\mathbb R^n$, $n\ge1$, with the surface measure $d\omega$ in the polar volume element $r^{n-1}\,dr\,d\omega$. Set $\rho=\log r$. The radial Mellin transform $\mathcal M$ is the unitary one-dimensional Fourier transform in $\rho$ of the profile $e^{n\rho/2}\psi(e^\rho\omega)$, leaving $\omega$ unchanged. With the negative Fourier phase its integral formula is

$$(\mathcal M\psi)(\lambda,\omega)=\frac{1}{\sqrt{2\pi}}\int_0^\infty r^{-i\lambda}\psi(r\omega)r^{n/2-1}\,dr.$$

The integral can be read first for smooth functions compactly supported away from $r=0$; the transform of an arbitrary $L^2$ state is understood in the $L^2$ sense.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Real $n$-space with the Euclidean norm](../../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [The L² Fourier transform agrees with the Fourier integral on L¹ ∩ L²](../../../fourier-transform/the-l2-fourier-transform-agrees-with-the-fourier-integral-on-l1-cap-l2.md): the unitary angular-frequency transform here divides the unnormalized Fourier integral in this reference by $\sqrt{2\pi}$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=299), 2nd ed., AMS Graduate Studies in Mathematics 157, §12.2, log-radius construction and (12.21)–(12.23), p. 287; §7.1, Theorem 7.5 and Lemma 7.6, p. 190, for the extended Fourier transform and its integral on integrable data.
