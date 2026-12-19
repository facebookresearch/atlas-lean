# Coordinate derivatives of the free-space volume potential

**Lemma (Kinnunen, Theorem 4.19, proof, Step 1).** Let $n\ge 2$, let $\Phi$ be the free-space fundamental solution of the negative Laplacian on $\mathbb R^n$, and let $f:\mathbb R^n\to\mathbb R$ be smooth with compact support. Define the volume potential by Lebesgue integration:

$$
u(x)=\int_{\mathbb R^n}\Phi(x-y)f(y)\,dy.
$$

Writing $\partial_j$ for differentiation in the $j$th coordinate, the first and second coordinate partial derivatives of $u$ are continuous and satisfy, for every $x\in\mathbb R^n$ and $1\le j,k\le n$,

$$
\begin{aligned}
\partial_j u(x)&=\int_{\mathbb R^n}\Phi(y)(\partial_j f)(x-y)\,dy,\\
\partial_j\partial_k u(x)&=\int_{\mathbb R^n}\Phi(y)(\partial_j\partial_k f)(x-y)\,dy.
\end{aligned}
$$

## Depends on

- [Free-space fundamental solution of the negative Laplacian](../../green-s-identities-and-green-s-functions/free-space-fundamental-solution.md): specifies the kernel in both dimensions $n=2$ and $n\ge 3$.
- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): here on all of $\mathbb R^n$.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): here for real-valued integrands.
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): reflect and translate the integration variable so that only the source factor depends on $x$.
- [Local integrability of the Newtonian and logarithmic kernels](local-integrability-of-the-newtonian-and-logarithmic-kernels.md): the kernel is integrable in absolute value on the fixed ball containing the supports of the source difference quotients for sufficiently small increments.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): pass the coordinate difference quotients through the integral, first for $f$ and then for $\partial_k f$. Boundedness and compact support of the source derivatives also give continuity of the resulting integrals.

## Sources

- Juha Kinnunen, *Partial Differential Equations* (Aalto University, 2025), [§4.4, Definition 4.16](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=111), p. 108 (kernel); [§4.5, Theorem 4.19, proof, Step 1](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=113), pp. 110–111 (coordinate differentiation and continuity).
