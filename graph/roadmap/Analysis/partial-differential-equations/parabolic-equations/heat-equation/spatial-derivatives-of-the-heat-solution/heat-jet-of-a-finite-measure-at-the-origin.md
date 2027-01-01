# The heat jet of a finite measure at the origin

Let $\mu$ be a finite nonnegative Borel measure on $\mathbb R^d$, $d\ge1$, let $\Phi_t(z)=(4\pi t)^{-d/2}e^{-|z|^2/(4t)}$ be the [heat kernel](../heat-kernel.md) of diffusivity one, and $u(x,t)=\int\Phi_t(x-y)\,d\mu(y)$ for $t>0$. For every $t>0$ the function $u(\cdot,t)$ is twice continuously differentiable, and its value $u_0$, gradient $g$ and Hessian $H$ at the origin are

$$
u_0=\int\Phi_t(y)\,d\mu(y),\qquad g=\int\frac{y}{2t}\Phi_t(y)\,d\mu(y),\qquad H=\int\Bigl(\frac{yy^{\mathsf T}}{4t^2}-\frac{I_d}{2t}\Bigr)\Phi_t(y)\,d\mu(y).
$$

Consequently

$$
(4\pi t)^{d/2}\begin{pmatrix}u_0&2tg^{\mathsf T}\\2tg&4t^2H+2tu_0I_d\end{pmatrix}=\int e^{-|y|^2/(4t)}\begin{pmatrix}1&y^{\mathsf T}\\y&yy^{\mathsf T}\end{pmatrix}d\mu(y).
$$

The integrals exist although $\mu$ need not have a finite moment, since $e^{-|y|^2/(4t)}$ times each entry of the matrices is bounded.

## Depends on

- [Fundamental solution of the heat equation](../heat-kernel.md)

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Gaussian majorants for the derivatives of the heat kernel](../heat-equation-on-euclidean-space/gaussian-majorants-for-heat-kernel-derivatives.md), with $\Phi_t=p_{2t}$ in the notation of that page, for the bounds of the integrands

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
