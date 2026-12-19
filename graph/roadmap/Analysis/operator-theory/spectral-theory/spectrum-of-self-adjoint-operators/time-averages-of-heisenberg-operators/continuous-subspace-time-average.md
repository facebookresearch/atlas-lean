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
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md): $A$ has dense domain $D(A)$ in the complex Hilbert space $H$. Inner products are linear in the second argument.
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): $H$ is separable as in the relative compactness convention.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): $P_A$ is the spectral resolution of the possibly unbounded operator $A$.
- [The unitary exponential of a self-adjoint operator](../../partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md): $U(t)=e^{-itA}$ is strongly continuous and unitary, preserves $D(A)$ and commutes there with $A$.
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): the additional boundedness hypothesis concerns $K$ itself, not just the resolvent composite.

## Proof depends on

- [Absolutely continuous, singular continuous and pure point spectral subspaces](../spectral-subspaces-of-the-three-measure-types.md): absolute continuity and singular continuity both exclude point masses; the pure point measure is supported on a countable set.
- [Orthogonal decomposition by spectral type](../orthogonal-decomposition-by-spectral-type.md): the continuous projection is the sum of the absolutely continuous and singular continuous projections. Its range reduces $A$.
- [Reducing subspace of a partially defined operator](../reducing-subspace-of-a-partially-defined-operator.md): for $w=P^{\mathrm c}\psi$ with $\psi\in D(A)$, both $w$ and $Aw$ are in the continuous subspace and $w\in D(A)$. Use the same resolvent parameter $z$ as in the compactness hypothesis: $KU(t)w=(KR_A(z))U(t)(A-zI)w$.
- [Scalar coefficient identity of the spectral integral](../../spectral-measures-and-integrals/integral/inner-spectral-integral-apply.md): for a continuous-subspace vector $w$, the coefficient $\langle v,U(t)w\rangle$ is the Fourier transform of $B\mapsto\langle v,P_A(B)w\rangle$. Its mass at $\lambda$ is zero since $P_A(\{\lambda\})w=0$.
- [Wiener’s continuous-time mean-square formula on the real line](../../../../harmonic-analysis/continuous-character-fourier-integrals/continuous-time-mean-square-of-a-fourier-transform-detects-the-atoms.md): use the finite complex measure formula on $\mathbb R$ for each coefficient, with kernel $e^{-it\lambda}$ and the one-sided interval $[0,T]$.
- [Every finite-dimensional real or complex inner product space has an orthonormal basis](../../../../hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md): take orthonormal coordinates in the range of each bounded finite-rank operator $F$. The squared norm is the sum of squared coordinate moduli, including the empty sum for zero range.
- [Adjoint of a bounded operator between Hilbert spaces](../../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): for a range basis vector $e_j$ use $v=F^*e_j$ in the scalar coefficient.
- [Additivity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): on $(0,T]$ the continuous squared coefficients are integrable. Average their finite sum term by term, then take the limit in the finite sum.
- [Compact operators are norm limits of finite-rank operators](../../../compact-and-fredholm/finite-rank-approximation-of-compact-operators/exists-tendsto-finite-rank-approx.md): for compact $B$ approximate $BU(t)w$ by $FU(t)w$ with error at most $\|B-F\|\,\|w\|$ uniformly in time. Apply this with $B=KR_A(z)$ after the domain reduction.
- [A point is in the closure of a set iff every basis element containing it meets the set](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/closure-basis-characterization.md): for bounded $K$, choose $\psi_n\in D(A)$ in balls of radius tending to zero about $\psi$. The corresponding orbit error is at most $\|K\|\,\|P^{\mathrm c}(\psi-\psi_n)\|$ uniformly in time.
- [Monotonicity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): for either approximation with uniform error $\delta$, bound the squared norm by twice the approximant’s squared norm plus $2\delta^2$ and average the inequality.
- [Integral of a constant](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md): after division by $T>0$ the constant error contributes $2\delta^2$. First make this term small, then take $T$ large for the fixed approximant.
- [Lebesgue measure of a half-open interval](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md): the averaging interval $(0,T]$ has length $T$ for $T>0$.

## Related topics

- [Wiener's atom-detection formula](../../../../harmonic-analysis/fourier-series/fourier-coefficients/fourier-coefficients-of-measures-on-the-circle/wiener-atom-detection.md): the base theorem averages integer-indexed Fourier coefficients of a probability measure on the circle. Here the finite-rank argument averages a Fourier transform over real times for a finite complex spectral measure on the line.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS Graduate Studies in Mathematics 157, [§5.2, Theorem 5.7, first limit in (5.18) and proof, p. 152](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=164), including the bounded-operator extension.
- In the same edition see [§3.3, (3.86)–(3.87) and Lemma 3.18, pp. 118–119](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=130) for the reducing subspaces, [§5.1, Theorem 5.1, pp. 145–146](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=157) for the unitary group and its domain, and [§5.2, (5.12)–(5.17), pp. 150–151](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=162) for the spectral coefficient, Theorem 5.5, the finite-rank expansion and relative compactness.
