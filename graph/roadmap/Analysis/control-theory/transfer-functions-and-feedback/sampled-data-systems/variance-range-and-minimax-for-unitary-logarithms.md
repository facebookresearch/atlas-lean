# Variance range of a self-adjoint operator, and the value $\pi^2$ of the least worst-case variance among logarithms of a unitary with full spectrum

Let $H$ be a nonzero complex Hilbert space, with inner product linear in the second slot. For a self-adjoint operator $A$ on $H$, possibly unbounded, with domain $D(A)$, put $V_A(f)=\|(A-\langle f,Af\rangle)f\|^2$ if $f\in D(A)$ and $V_A(f)=+\infty$ otherwise.

**Theorem.**

1. For a self-adjoint $A$ on $H$: if $A$ is unbounded, $\sup_{\|f\|=1}V_A(f)=+\infty$; if $A$ is bounded, $\sup_{\|f\|=1}V_A(f)=\bigl(\max\sigma(A)-\min\sigma(A)\bigr)^2/4$.
2. Let $U$ be a unitary on $H$ whose spectrum is the whole unit circle. Every bounded self-adjoint $A$ with $e^{-iA}=U$ has $\max\sigma(A)-\min\sigma(A)\ge2\pi$. Hence

$$
\min_{e^{-iA}=U}\ \sup_{\|f\|=1}V_A(f)=\pi^2,
$$

and the minimum is attained exactly by the bounded self-adjoint $A$ with $e^{-iA}=U$ and $\max\sigma(A)-\min\sigma(A)=2\pi$; such $A$ exist, for example the lifted logarithms $B_c$ of [At a minimizing center $c$, the logarithm of a unitary with angles lifted into $[c-\pi,c+\pi)$ attains the least variance, with no angle mass at the cut and lifted mean $c$](lifted-logarithm-attains-the-least-variance.md), for every real $c$.

## Depends on

- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the projection-valued measure $E_A$ and $e^{-iA}$ on an arbitrary Hilbert space.
- [At a minimizing center $c$, the logarithm of a unitary with angles lifted into $[c-\pi,c+\pi)$ attains the least variance, with no angle mass at the cut and lifted mean $c$](lifted-logarithm-attains-the-least-variance.md), for the lifted logarithms $B_c$.

## Proof depends on

- [Spectral integration against a projection-valued measure](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md), for bounded Borel functions of $A$: inverses of $\lambda-A$ off zero spectral windows, approximate eigenvectors in nonzero ones, and the inverse of $e^{-i\theta_0}-e^{-iA}$ for a missed angle.
- [Popoviciu's inequality for bounded random variables](../../../inequalities/kantorovich-bhatia-davis-and-popoviciu-inequalit/popoviciu-inequality-for-random-variables.md), for the upper bound when $A$ is bounded.
- The variance formula $V_A(f)=\int(\lambda-\langle f,Af\rangle)^2\,d\nu_f(\lambda)$ for $f\in D(A)$, from the calculus linked under Depends on.
- The closed graph theorem: an everywhere-defined closed operator is bounded.

## Expansion

- Formalize the theorem.

## Sources

- Derived here.
