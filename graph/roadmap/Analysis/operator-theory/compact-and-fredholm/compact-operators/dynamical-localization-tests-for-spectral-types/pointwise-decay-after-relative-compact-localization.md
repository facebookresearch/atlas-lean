# Pointwise decay after relative compact localization

Let $A$ be self-adjoint on a separable complex Hilbert space, $E$ its spectral measure and $P^{\rm ac}$ the orthogonal projection onto the subspace of vectors $v$ for which $\|E(\cdot)v\|^2$ is absolutely continuous with respect to Lebesgue measure. Write $U(t)=e^{-itA}$. Let $K$ be a linear operator with $D(A)\subseteq D(K)$, and suppose $K(A-iI)^{-1}$ is compact. Then for every $\psi\in D(A)$,

$$\lim_{t\to+\infty}\|K e^{-itA}P^{\rm ac}\psi\|=0.$$

If $K$ is bounded on the whole Hilbert space, the conclusion holds for every $\psi$ there. No averaging in time appears in this absolutely continuous assertion.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [The unitary exponential of a self-adjoint operator](../../../spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)
- [Densely defined Hilbert operators and their adjoints](../../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Projection-valued measures on a Hilbert space](../../../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Absolute continuity of a vector measure with respect to another](../../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/absolute-continuity-of-measures/absolutely-continuous.md)
- [Is Compact Operator iff mem topological Closure finite Rank Submodule](../../finite-rank-closure/is-compact-operator-iff-mem-topological.md)

## Proof depends on

- [Spectral integration against a projection-valued measure](../../../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): a matrix coefficient of the orbit is the Fourier transform of its finite complex coefficient measure.
- [Finite complex coefficient measure of a PVM](../../../spectral-theory/spectral-measures-and-integrals/scalar-measure/scalar-measure.md): for every Lebesgue-null $B$ and absolutely continuous vector $v$, $E(B)v=0$, so each coefficient $\langle h,E(B)v\rangle$ vanishes.
- [Radon–Nikodym theorem for finite signed measures](../../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/with-density-rn-deriv-eq.md): apply the signed-measure density formula to the real and imaginary parts of the finite coefficient measure.
- [The Radon–Nikodym derivative of a finite signed measure is integrable](../../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/integrable-rn-deriv.md): both signed densities are integrable, so their complex combination has an integrable absolute value.
- [Compact operators send weakly null sequences to norm null sequences](../../complete-continuity-of-compact-operators/tendsto-apply-of-is-compact-operator-of-2.md): Fourier decay of all coefficients gives weak convergence to zero along every sequence $t_j\to+\infty$. Apply the compact product $K(A-iI)^{-1}$, not $K$ alone, to the orbit of $(A-iI)P^{\rm ac}\psi$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the absolutely continuous subspace reduces $A$, so the latter initial vector remains absolutely continuous; the resolvent commutes with $U(t)$. For bounded $K$, approximate general data by domain vectors and use unitarity uniformly in time.
- [Weak decay of absolutely continuous spectral orbits](weak-decay-of-absolutely-continuous-spectral-orbits.md)

## Expansion

The weak-decay lemma isolates the Fourier argument that gives weak convergence of the absolutely continuous orbit before the compact resolvent product is applied. Attach the real-line Riemann–Lebesgue lemma for integrable densities used in that argument (Teschl, §5.2, p. 151, and the proof of Theorem 5.7, p. 152).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=164), 2nd ed., AMS Graduate Studies in Mathematics 157, §5.2, coefficient measures and time evolution on p. 151, (5.17), and the second limit of Theorem 5.7, (5.18), p. 152; Lemma 7.7, p. 191. The separability convention is fixed in §1.2, p. 48.
- The Fourier-decay step for the integrable density is [the Riemann–Lebesgue lemma in pinned Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/RiemannLebesgueLemma.lean#L175-L179); the frequency is rescaled by $2\pi$.
