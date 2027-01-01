# The heat evolution of a finite measure is positive and twice differentiable

Fix $k>0$, $t>0$ and $n\ge1$, and let $\mu$ be a nonzero finite positive Borel measure on $\mathbb R^n$. With $K_t(z)=(4\pi kt)^{-n/2}\exp(-|z|^2/(4kt))$ put $u(x)=\int K_t(x-y)\,d\mu(y)$. Then $u$ is positive and twice continuously differentiable on $\mathbb R^n$, and with $s=2kt$ its gradient and Hessian are the integrals of those of the kernel:

$$
\nabla u(x)=\int\frac{y-x}{s}\,K_t(x-y)\,d\mu(y),\qquad
\nabla^2u(x)=\int\Bigl(\frac{(y-x)(y-x)^{\mathsf T}}{s^2}-\frac{I}{s}\Bigr)K_t(x-y)\,d\mu(y).
$$

## Depends on

- [Fundamental solution of the heat equation](../heat-equation/heat-kernel.md)
- [Hessian matrix](../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [The heat kernel is positive](../heat-equation/heat-kernel-pos.md)
- [Gaussian majorants for the derivatives of the heat kernel](../heat-equation/heat-equation-on-euclidean-space/gaussian-majorants-for-heat-kernel-derivatives.md): spatial derivatives of the kernel are polynomials times the kernel.
- For each $j$, $|z|^je^{-|z|^2/(4kt)}$ is bounded on $\mathbb R^n$ (plain text).
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): differentiation under the integral, twice.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): continuity of the second derivatives.
- The integral of a nonnegative integrable function is positive exactly when the function is positive on a set of positive measure (Mathlib, `MeasureTheory.integral_pos_iff_support_of_nonneg`).

## Expansion

- Formalize positivity and twice continuous differentiability of the heat evolution of a finite measure.

## Sources

- The result is derived here.
