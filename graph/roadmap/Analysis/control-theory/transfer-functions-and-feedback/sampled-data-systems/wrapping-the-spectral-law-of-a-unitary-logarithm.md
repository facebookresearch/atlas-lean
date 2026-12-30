# The spectral law at a unit vector of any self-adjoint logarithm of a unitary wraps onto the angle law of the unitary

Let $H$ be a nonzero complex Hilbert space, with inner product linear in the second slot, and let $U$ be a unitary operator on $H$. Write $\mathbb T=\mathbb R/2\pi\mathbb Z$ and let $E_U$ be the projection-valued measure of $U$ carried to angles by $\theta\mapsto e^{-i\theta}$, so that $U=\int e^{-i\theta}\,dE_U(\theta)$. For a unit vector $f$ let $\mu_f(B)=\|E_U(B)f\|^2$ for Borel $B\subseteq\mathbb T$, a Borel probability measure with $\langle f,U^nf\rangle=\int e^{-in\theta}\,d\mu_f(\theta)$ for $n\in\mathbb Z$. For $c\in\mathbb R$ write $d(\theta,c)=\min_{k\in\mathbb Z}|\theta-c+2\pi k|$, for any representative of $\theta$, and $\Phi_f(c)=\int d(\theta,c)^2\,d\mu_f(\theta)$.

**Lemma.** Let $A$ be a logarithm of $U$: a self-adjoint operator on $H$, possibly unbounded, with $e^{-iA}=U$. Let $\nu_f(B)=\|E_A(B)f\|^2$ for Borel $B\subseteq\mathbb R$, where $E_A$ is the projection-valued measure of $A$, and let $q:\mathbb R\to\mathbb T$ be the quotient map. Then $\nu_f(q^{-1}(B))=\mu_f(B)$ for every Borel $B\subseteq\mathbb T$.

## Depends on

- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Multiplication representation of a bounded normal operator on a separable Hilbert space](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/bounded-normal-spectral-multiplication.md) and [Hilbert direct sum of representations](../../../operator-algebras/representations-and-states/hilbert-direct-sum/hilbert-direct-sum.md): $E_U$ exists on an arbitrary $H$, as the direct sum of the projection-valued measures on a maximal orthogonal family of cyclic subspaces $\overline{\operatorname{span}}\{U^jg:j\in\mathbb Z\}$, each separable and reducing $U$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): $E_A$ and $e^{-iA}$ on an arbitrary Hilbert space.

## Proof depends on

- The Borel calculus of $A$ linked above: $U^k=e^{-ikA}$ is the bounded function $\lambda\mapsto e^{-ik\lambda}$ of $A$, so $\langle f,U^kf\rangle=\int e^{-ik\lambda}\,d\nu_f(\lambda)$ for $k\in\mathbb Z$.
- [Continuous integral representation of CFC coefficients](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/normal-operator-coefficient-measures/normal-cfccoefficient-measure-represents.md), for $\langle f,U^kf\rangle=\int e^{-ik\theta}\,d\mu_f(\theta)$.
- [Fourier coefficients of a measure on the circle](../../../harmonic-analysis/fourier-series/fourier-coefficients/fourier-coefficients-of-measures-on-the-circle/fourier-coeff-measure.md): the two probability measures $q_*\nu_f$ and $\mu_f$ on $\mathbb T$ have the same Fourier coefficients.
- [Fejér's theorem: uniform convergence of Cesàro–Fourier means](../../../harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md) and [Finite measures are determined by integrals of bounded continuous functions](../../../../MeasureTheory/measures/regular-measures/measures-determined-by-continuous-integrals.md): trigonometric polynomials are uniformly dense in the continuous functions on $\mathbb T$, so equal Fourier coefficients give equal measures.

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
