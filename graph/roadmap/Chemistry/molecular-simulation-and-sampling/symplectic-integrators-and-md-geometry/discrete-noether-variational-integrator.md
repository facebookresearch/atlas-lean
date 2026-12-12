# Discrete Noether Theorem for Variational Integrators

The discrete Euler-Lagrange equations of a regular discrete Lagrangian define a symplectic map, and invariance of the discrete Lagrangian under a Lie group action makes the discrete momentum map exactly conserved; velocity Verlet arises from the trapezoidal discrete Lagrangian.

Let $\mathcal Q\subset\mathbb{R}^d$ be open and $L_d:\mathcal Q\times\mathcal Q\to\mathbb{R}$ smooth, with partial gradients $D_1L_d,D_2L_d$. A sequence $(q_k)$ is a discrete trajectory if the discrete Euler-Lagrange equations hold:

$$
D_2L_d(q_{k-1},q_k)+D_1L_d(q_k,q_{k+1})=0 .
$$

Define momenta $p_k=-D_1L_d(q_k,q_{k+1})$; along a discrete trajectory also $p_{k+1}=D_2L_d(q_k,q_{k+1})$. Assume $L_d$ is regular, meaning the matrix $D_1D_2L_d$ is invertible, so that on suitable open sets the relations $p_0=-D_1L_d(q_0,q_1)$, $p_1=D_2L_d(q_0,q_1)$ define a local diffeomorphism $\widetilde F:(q_0,p_0)\mapsto(q_1,p_1)$.

Theorem. (i) $\widetilde F$ preserves $\omega=\sum_i dq_i\wedge dp_i$. (ii) Let a Lie group $G$ with Lie algebra $\mathfrak g$ act smoothly on $\mathcal Q$, with infinitesimal generators $\xi_{\mathcal Q}(q)=\frac{d}{ds}\exp(s\xi)\cdot q|_{s=0}$, and suppose $L_d(g\cdot q_0,g\cdot q_1)=L_d(q_0,q_1)$ for all $g\in G$ and all pairs with both sides defined. Then for every $\xi\in\mathfrak g$ the quantity $J_\xi(q_k,p_k)=p_k\cdot\xi_{\mathcal Q}(q_k)$ is independent of $k$ along every discrete trajectory. (iii) For $L(q,v)=\tfrac12v^{\mathsf T}Mv-V(q)$ with $M$ symmetric positive definite, $V$ smooth and $h>0$, the trapezoidal discrete Lagrangian

$$
L_d(q_0,q_1)=\frac h2\Bigl[L\Bigl(q_0,\frac{q_1-q_0}{h}\Bigr)+L\Bigl(q_1,\frac{q_1-q_0}{h}\Bigr)\Bigr]
$$

is regular on $\mathbb{R}^d\times\mathbb{R}^d$ and its map $\widetilde F$ is the globally defined velocity Verlet step $q_1=q_0+hM^{-1}\bigl(p_0-\tfrac h2\nabla V(q_0)\bigr)$, $p_1=p_0-\tfrac h2\bigl(\nabla V(q_0)+\nabla V(q_1)\bigr)$.

## Context

Variational integrators explain at once why velocity Verlet is symplectic and why it exactly conserves total linear and angular momentum for translation- and rotation-invariant molecular potentials.

## Depends on

None.

## Proof depends on

None.

## Expansion

For (i), $L_d$ is a type-one generating function: along the graph of $\widetilde F$ one has $dL_d=-p_0\cdot dq_0+p_1\cdot dq_1$, and applying the exterior derivative gives $\sum_i dq_{1,i}\wedge dp_{1,i}=\sum_i dq_{0,i}\wedge dp_{0,i}$. For (ii), differentiate the invariance identity along $g=\exp(s\xi)$ at $s=0$ to obtain $D_1L_d(q_k,q_{k+1})\cdot\xi_{\mathcal Q}(q_k)+D_2L_d(q_k,q_{k+1})\cdot\xi_{\mathcal Q}(q_{k+1})=0$, which reads $p_k\cdot\xi_{\mathcal Q}(q_k)=p_{k+1}\cdot\xi_{\mathcal Q}(q_{k+1})$. For (iii), compute $D_1L_d=-M(q_1-q_0)/h-\tfrac h2\nabla V(q_0)$ and $D_2L_d=M(q_1-q_0)/h-\tfrac h2\nabla V(q_1)$ and $D_1D_2L_d=-M/h$. Needed prerequisites are the implicit function theorem for regularity, exterior calculus on $\mathbb{R}^{2d}$, and infinitesimal generators of smooth group actions.

## Sources

- J. E. Marsden, M. West, Discrete mechanics and variational integrators, Acta Numerica 10 (2001) 357-514. [doi:10.1017/S096249290100006X](https://doi.org/10.1017/S096249290100006X)
