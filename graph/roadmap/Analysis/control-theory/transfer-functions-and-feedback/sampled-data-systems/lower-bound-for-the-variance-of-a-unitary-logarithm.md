# Every self-adjoint logarithm of a unitary has variance at a unit vector at least the least mean squared circular distance of the angle law

Let $H$ be a nonzero complex Hilbert space, with inner product linear in the second slot, and let $U$ be a unitary operator on $H$. Write $\mathbb T=\mathbb R/2\pi\mathbb Z$ and let $E_U$ be the projection-valued measure of $U$ carried to angles by $\theta\mapsto e^{-i\theta}$, so that $U=\int e^{-i\theta}\,dE_U(\theta)$. For a unit vector $f$ let $\mu_f(B)=\|E_U(B)f\|^2$ for Borel $B\subseteq\mathbb T$, a Borel probability measure with $\langle f,U^nf\rangle=\int e^{-in\theta}\,d\mu_f(\theta)$ for $n\in\mathbb Z$. For $c\in\mathbb R$ write $d(\theta,c)=\min_{k\in\mathbb Z}|\theta-c+2\pi k|$, for any representative of $\theta$, and $\Phi_f(c)=\int d(\theta,c)^2\,d\mu_f(\theta)$. For a self-adjoint operator $A$ on $H$, possibly unbounded, with domain $D(A)$, put $V_A(f)=\|(A-\langle f,Af\rangle)f\|^2$ if $f\in D(A)$ and $V_A(f)=+\infty$ otherwise. A *logarithm* of $U$ is a self-adjoint $A$ with $e^{-iA}=U$, the exponential taken by spectral calculus.

**Lemma.** The function $\Phi_f$ is continuous and $2\pi$-periodic, so it attains a minimum. For every logarithm $A$ of $U$,

$$
V_A(f)\ \ge\ \min_{c\in\mathbb R}\Phi_f(c).
$$

## Depends on

- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Multiplication representation of a bounded normal operator on a separable Hilbert space](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/bounded-normal-spectral-multiplication.md) and [Hilbert direct sum of representations](../../../operator-algebras/representations-and-states/hilbert-direct-sum/hilbert-direct-sum.md): $E_U$ exists on an arbitrary $H$, as the direct sum of the projection-valued measures on a maximal orthogonal family of cyclic subspaces $\overline{\operatorname{span}}\{U^jg:j\in\mathbb Z\}$, each separable and reducing $U$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): logarithms and $D(A)$ on an arbitrary Hilbert space.

## Proof depends on

- [The spectral law at a unit vector of any self-adjoint logarithm of a unitary wraps onto the angle law of the unitary](wrapping-the-spectral-law-of-a-unitary-logarithm.md), to move the integral of $\lambda\mapsto d(q(\lambda),m)^2$ from $\nu_f$ to $\mu_f$.
- The calculus linked above: for $f\in D(A)$, which means $\int\lambda^2\,d\nu_f<\infty$, one has $\langle f,Af\rangle=\int\lambda\,d\nu_f=m$ and $V_A(f)=\int(\lambda-m)^2\,d\nu_f(\lambda)$; for $f\notin D(A)$, $V_A(f)=+\infty$.
- [Monotonicity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md), with the pointwise bound $(\lambda-m)^2\ge d(q(\lambda),m)^2$.
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md), on the compact interval $[0,2\pi]$, for the minimum of $\Phi_f$; continuity follows from $|d(\theta,c)^2-d(\theta,c')^2|\le2\pi|c-c'|$.

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
