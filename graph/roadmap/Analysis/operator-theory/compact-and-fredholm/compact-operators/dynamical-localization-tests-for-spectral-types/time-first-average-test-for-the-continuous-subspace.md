# Time-first average test for the continuous subspace

Let $A$ be self-adjoint on a separable complex Hilbert space $H$, $U(t)=e^{-itA}$, and $(K_n)$ a sequence of bounded operators on $H$. Suppose $K_n(A-iI)^{-1}$ is compact for each $n$ and $K_nv\to v$ in norm for every $v\in H$. Write $H_{\rm c}$ for the continuous spectral subspace, the orthogonal complement of the closed span of all eigenvectors. Then $\psi\in H_{\rm c}$ if and only if

$$\lim_{n\to\infty}\lim_{T\to\infty}\frac1T\int_0^T\|K_nU(t)\psi\|\,dt=0.$$

The time average is of the norm, not a vector average; the time limit is taken before the localizer limit.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [The unitary exponential of a self-adjoint operator](../../../spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)
- [Densely defined Hilbert operators and their adjoints](../../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Projection-valued measures on a Hilbert space](../../../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Is Compact Operator iff mem topological Closure finite Rank Submodule](../../finite-rank-closure/is-compact-operator-iff-mem-topological.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Uniform orbit test for the pure point subspace](uniform-orbit-test-for-the-pure-point-subspace.md): for a nonzero pure point component $p$ and all sufficiently large $n$, $\|K_nU(t)p\|\ge\|p\|/2$ uniformly in $t$. The average norm from the continuous component tends to zero for each such $n$; the reverse triangle inequality keeps the full average away from zero.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the continuous and pure point spaces reduce the evolution; their orthogonal sum is the whole space.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): apply Cauchy–Schwarz for normalized Lebesgue measure on the time interval. This bounds the mean norm by the square root of the mean square.
- [Mean-square decay on the continuous spectral subspace](../../../spectral-theory/spectrum-of-self-adjoint-operators/time-averages-of-heisenberg-operators/continuous-subspace-time-average.md): equation (5.18) gives the mean-square input for each fixed bounded localizer.
- [Fixed-localizer mean-norm decay on the continuous subspace](fixed-localizer-mean-norm-decay-on-the-continuous-subspace.md): converts that estimate into the vanishing inner time average for each continuous component.

## Expansion


The fixed-localizer lemma supplies the inner mean-norm limit on the continuous subspace by applying Cauchy–Schwarz to (5.18). Complete the linked mean-square estimate and the uniform pure-point orbit estimate to supply both inputs to the characterization.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=164), 2nd ed., AMS Graduate Studies in Mathematics 157, §5.2, Theorem 5.8, first identity in (5.19), p. 152, and proof using (5.18) and (5.20), p. 153. The separability convention is fixed in §1.2, p. 48.
