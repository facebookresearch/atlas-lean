# Ge-Marsden Theorem on Energy-Preserving Symplectic Integrators

If a symplectic one-step method conserves the energy exactly and the Hamiltonian has no first integrals other than functions of itself, then the method coincides, to all orders in the step size, with the exact flow run for an energy-dependent reparametrized time.

Let $U\subset\mathbb{R}^{2d}$ be open and simply connected, $H:U\to\mathbb{R}$ smooth, and $\varphi^H_t$ the flow of $\dot y=J^{-1}\nabla H(y)$. Assume no other first integrals: every smooth $G:U\to\mathbb{R}$ with Poisson bracket $\{G,H\}=0$ on $U$ has the form $G=g\circ H$ for a smooth $g:H(U)\to\mathbb{R}$.

Let $\Phi_h:U\to\mathbb{R}^{2d}$ be a one-step method, smooth in $(h,y)$ for $|h|\le h_1$, consistent with the vector field ($\Phi_0=\mathrm{id}$ and $\partial_h\Phi_h|_{h=0}=J^{-1}\nabla H$), such that for each such $h$ the map $\Phi_h$ is symplectic and $H\circ\Phi_h=H$ on $U$.

Then there are smooth functions $\tau_2,\tau_3,\dots:H(U)\to\mathbb{R}$ such that for every $N\ge 1$ and every compact $K\subset U$

$$
\Phi_h(y)=\varphi^H_{\tau_{h,N}(H(y))}(y)+O(h^{N+1}),\qquad \tau_{h,N}(E)=h+\sum_{j=2}^{N}h^{j}\tau_j(E),
$$

uniformly for $y\in K$ as $h\to 0$.

## Context

This no-go result separates the two main families of geometric integrators for molecular dynamics: constant-step symplectic schemes, which only conserve a shadow energy, and energy-momentum schemes, which conserve the energy but are not symplectic.

## Depends on

None.

## Proof depends on

None.

## Expansion

By backward error analysis there is a modified vector field $\tilde f=f+hf_2+h^2f_3+\dots$ with $\Phi_h=\varphi^{\tilde f_N}_h+O(h^{N+1})$ for each truncation, and symplecticity of $\Phi_h$ on simply connected $U$ makes every $f_j=J^{-1}\nabla H_j$ globally Hamiltonian. Exact energy conservation gives $H\circ\varphi^{\tilde H_N}_h=H+O(h^{N+1})$, and an induction on $j$ using $\frac{d}{dt}H(\varphi_t)=\{H,\tilde H_N\}$ shows $\{H,H_j\}=0$ for every $j$. The no-other-integrals hypothesis gives $H_j=g_j\circ H$, so the truncated modified vector field is $(1+\sum_j h^{j-1}g_j'(H))J^{-1}\nabla H$, whose flow is the $H$-flow at the rescaled time $h+\sum_j h^j g_j'(H)$; set $\tau_j=g_j'$. Needed prerequisites are the existence and uniqueness of the modified equation for smooth one-step maps, the Hamiltonian character of the modified field for symplectic maps, and the time-reparametrization lemma for vector fields of the form $c(H)J^{-1}\nabla H$.

## Sources

- Z. Ge, J. E. Marsden, Lie-Poisson Hamilton-Jacobi theory and Lie-Poisson integrators, Phys. Lett. A 133 (1988) 134-139. [doi:10.1016/0375-9601(88)90773-6](https://doi.org/10.1016/0375-9601%2888%2990773-6)
- E. Hairer, C. Lubich, G. Wanner, Geometric Numerical Integration, 2nd ed., Springer Series in Computational Mathematics 31 (2006), Chapter IX. [doi:10.1007/3-540-30666-8](https://doi.org/10.1007/3-540-30666-8)
