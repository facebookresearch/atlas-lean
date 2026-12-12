# Explicit Leading-Order Shadow Hamiltonian of Velocity Verlet

Velocity Verlet is, to fifth order per step, the exact flow of an explicit shadow Hamiltonian that corrects the energy at order $h^2$ by a Hessian term and a squared-force term; only even powers of $h$ occur, and for the harmonic oscillator it matches the exact discrete invariant.

Let $M$ be symmetric positive definite, $V:\mathbb{R}^d\to\mathbb{R}$ smooth, $H(q,p)=\tfrac12p^{\mathsf T}M^{-1}p+V(q)$, and let $\Phi_h$ be velocity Verlet (kick-drift-kick):

$$
p_{1/2}=p-\tfrac h2\nabla V(q),\qquad q'=q+hM^{-1}p_{1/2},\qquad p'=p_{1/2}-\tfrac h2\nabla V(q').
$$

Put

$$
\widetilde H_h=H+h^2\Bigl(\tfrac1{12}\,p^{\mathsf T}M^{-1}\nabla^2V(q)M^{-1}p-\tfrac1{24}\,\nabla V(q)^{\mathsf T}M^{-1}\nabla V(q)\Bigr).
$$

Theorem. (i) For every compact $K\subset\mathbb{R}^{2d}$, $\Phi_h(y)-\varphi^{\widetilde H_h}_h(y)=O(h^5)$ uniformly for $y\in K$, where $\varphi^{G}_t$ is the exact flow of $G$. (ii) The formal modified Hamiltonian of $\Phi_h$ has the form $H+h^2H_3+h^4H_5+\dots$ with no odd powers of $h$, and $H_3$ is the bracketed term above. (iii) For $d=1$, $M=1$, $V(q)=\tfrac12\omega^2q^2$ with $0<h\omega<2$, the quadratic form $I_h=\tfrac12p^2+\tfrac12\omega^2(1-\tfrac14h^2\omega^2)q^2$ is exactly invariant, $I_h\circ\Phi_h=I_h$, and $\widetilde H_h=(1+\tfrac16h^2\omega^2)I_h+O(h^4)$ uniformly on compact sets.

## Context

This explicit shadow Hamiltonian is what molecular dynamics codes monitor to verify that a simulation is behaving as a symplectic integrator should, and it is the shadow energy used in shadow hybrid Monte Carlo with Verlet proposals.

## Depends on

- [Exponentially Long Energy Conservation via Modified Hamiltonian](backward-error-modified-hamiltonian.md)

## Proof depends on

None.

## Expansion

Write $\Phi_h=\varphi^{V}_{h/2}\circ\varphi^{T}_{h}\circ\varphi^{V}_{h/2}$ with $T=\tfrac12p^{\mathsf T}M^{-1}p$, and apply the symmetric Baker-Campbell-Hausdorff formula to the Lie derivatives, which gives the modified Hamiltonian $T+V+h^2\bigl(\tfrac1{12}\{T,\{T,V\}\}-\tfrac1{24}\{V,\{V,T\}\}\bigr)+O(h^4)$ with the convention $\{F,G\}=\nabla_qF\cdot\nabla_pG-\nabla_pF\cdot\nabla_qG$; evaluating the brackets gives $\{T,\{T,V\}\}=p^{\mathsf T}M^{-1}\nabla^2V\,M^{-1}p$ and $\{V,\{V,T\}\}=\nabla V^{\mathsf T}M^{-1}\nabla V$. The absence of odd powers follows from symmetry of $\Phi_h$ (the adjoint method has modified Hamiltonian obtained by $h\mapsto-h$). Part (iii) is a direct computation: the linear step map preserves the quadratic form $p^2+\omega^2(1-\tfrac14h^2\omega^2)q^2$, and expanding $\widetilde H_h$ for this $V$ gives $\tfrac12p^2(1+\tfrac16h^2\omega^2)+\tfrac12\omega^2q^2(1-\tfrac1{12}h^2\omega^2)$. Needed prerequisites are the symmetric BCH formula for vector fields, the Lie-derivative representation of flows, and the existence of modified Hamiltonians for symplectic methods.

## Sources

- R. D. Skeel, D. J. Hardy, Practical construction of modified Hamiltonians, SIAM J. Sci. Comput. 23 (2001) 1172-1188. [doi:10.1137/S106482750138318X](https://doi.org/10.1137/S106482750138318X)
- E. Hairer, C. Lubich, G. Wanner, Geometric Numerical Integration, 2nd ed., Springer Series in Computational Mathematics 31 (2006), Chapter IX. [doi:10.1007/3-540-30666-8](https://doi.org/10.1007/3-540-30666-8)
