# Mean-square decay on the continuous spectral subspace

Let $A$ be self-adjoint and $K$ relatively compact with respect to $A$. Write $P_A$ for the spectral measure and $P^{\mathrm c}$ for the orthogonal projection onto the continuous spectral subspace: the vectors $v$ for which $\|P_A(\{\lambda\})v\|^2=0$ for every real $\lambda$. For every $\psi\in D(A)$,

$$\lim_{T\to\infty}\frac1T\int_0^T\|K e^{-itA}P^{\mathrm c}\psi\|^2\,dt=0.$$

If $K$ is also bounded on the whole Hilbert space, this holds for every $\psi\in H$. The conclusion for the continuous subspace is a time-average statement, not pointwise decay.

## Depends on

- [Compactness relative to a self-adjoint generator](compactness-relative-to-a-self-adjoint-generator.md)
- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Projection-valued measures on a Hilbert space](../../spectral-measures-and-integrals/projection-valued-measures.md)
- [Finite complex coefficient measure of a PVM](../../spectral-measures-and-integrals/scalar-measure/scalar-measure.md)
- [Orthogonal projection](../../../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Compact operators are norm limits of finite-rank operators](../../../compact-and-fredholm/finite-rank-approximation-of-compact-operators/exists-tendsto-finite-rank-approx.md): approximate compact operators in norm after testing finite-rank operators; for $\psi\in D(A)$ factor through a compact $KR_A(z)$, and for bounded $K$ extend by density.
- [Scalar coefficient identity of the spectral integral](../../spectral-measures-and-integrals/integral/inner-spectral-integral-apply.md): each evolving matrix coefficient is the Fourier transform of its spectral coefficient measure. For $w=P^{\rm c}\psi$ the mass of any such coefficient measure at $\lambda$ is $\langle v,P_A(\{\lambda\})w\rangle=0$, since $P_A(\{\lambda\})w=0$.

## Expansion

Attach the continuous-time Wiener identity (5.14) for finite complex measures on the real line, applied to the atomless spectral coefficient measures in (5.15)–(5.18).

## Related topics

- [Wiener's atom-detection formula](../../../../harmonic-analysis/fourier-series/fourier-coefficients/fourier-coefficients-of-measures-on-the-circle/wiener-atom-detection.md): the base theorem averages integer-indexed Fourier coefficients of a probability measure on the circle. Here the finite-rank argument averages a Fourier transform over real times for a finite complex spectral measure on the line.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=164), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.3, (3.86)–(3.87), pp. 118–119; §5.2, Theorem 5.7, continuous-subspace part of (5.18), p. 152, following (5.12)–(5.16), pp. 150–151.
