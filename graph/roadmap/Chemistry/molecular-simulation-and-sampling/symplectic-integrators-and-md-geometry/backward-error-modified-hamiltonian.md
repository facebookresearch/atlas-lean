# Exponentially Long Energy Conservation via Modified Hamiltonian

A symplectic integrator of order $p$ applied to an analytic Hamiltonian is, up to an exponentially small error, the exact flow of a modified Hamiltonian; hence the energy error stays $O(h^p)$ over exponentially long times.

Let $U\subset\mathbb{R}^{2d}$ be open, $J$ the canonical structure matrix, and $H:U\to\mathbb{R}$ real-analytic. Fix a compact set $K\subset U$ and assume that $H$ extends holomorphically, with bounded gradient, to a complex neighbourhood of radius $2R>0$ of $K$. Let $\Phi_h$ be a symplectic one-step method of order $p\ge 1$ for $\dot y=J^{-1}\nabla H(y)$ whose map is real-analytic in $(h,y)$ and satisfies the analytic bounds of a Runge-Kutta or splitting method built from $H$ (in particular its Taylor coefficients in $h$ admit Cauchy-type estimates on the complex neighbourhood).

Then there are constants $h_0>0$ and $C>0$, depending only on $R$, the bound on $\nabla H$ and the method, with the following property. For $0<h\le h_0$ there is a truncation index $N=N(h)$ of order $h_0/h$ and a truncated modified Hamiltonian

$$
\widetilde H(y)=H(y)+h^{p}H_{p+1}(y)+\dots+h^{N-1}H_{N}(y),
$$

with real-analytic coefficients $H_j$ determined by the method, such that for all $y\in K$

$$
\bigl|\Phi_h(y)-\varphi^{\widetilde H}_h(y)\bigr|\le C\,h\,e^{-h_0/h},\qquad \bigl|\widetilde H(y)-H(y)\bigr|\le C\,h^{p},
$$

where $\varphi^{\widetilde H}_t$ is the exact flow of $\widetilde H$. Consequently, if the numerical orbit $y_{n+1}=\Phi_h(y_n)$ satisfies $y_n\in K$ for all $n$ with $0\le nh\le e^{h_0/(2h)}$, then for those $n$

$$
\bigl|\widetilde H(y_n)-\widetilde H(y_0)\bigr|\le C\,e^{-h_0/(2h)},\qquad \bigl|H(y_n)-H(y_0)\bigr|\le C\,h^{p}.
$$

## Context

This is the backward-error explanation of why symplectic molecular dynamics integrators such as velocity Verlet show bounded energy fluctuations and no drift over very long simulations. The conserved modified Hamiltonian is the shadow Hamiltonian used in shadow-energy diagnostics and shadow hybrid Monte Carlo.

## Depends on

None.

## Proof depends on

None.

## Expansion

First construct the formal modified vector field $\tilde f=f+h^p f_{p+1}+\dots$ by matching Taylor series of $\Phi_h$ and of the modified flow, and prove that each $f_j$ is Hamiltonian because $\Phi_h$ is symplectic (on a simply connected neighbourhood, using the Poincaré lemma). Next prove Cauchy-type bounds $\|f_j\|\le C (cj)^{j}$ on shrinking complex neighbourhoods by a recursive estimate, and choose $N\approx h_0/h$ to minimise the truncation error, giving the $h e^{-h_0/h}$ local defect. Then telescope: $\widetilde H(y_{n})-\widetilde H(y_0)$ is a sum of $n$ local defects, each $O(h e^{-h_0/h})$ by the Lipschitz bound of $\widetilde H$ on $K$, which yields the $e^{-h_0/(2h)}$ bound for $nh\le e^{h_0/(2h)}$; finally combine with $\widetilde H-H=O(h^p)$. Required foundations are holomorphic Cauchy estimates in several variables, analytic flows and their dependence on parameters, and the correspondence between symplectic near-identity maps and Hamiltonian vector fields.

## Sources

- G. Benettin, A. Giorgilli, On the Hamiltonian interpolation of near-to-the-identity symplectic mappings with application to symplectic integration algorithms, J. Stat. Phys. 74 (1994) 1117-1143. [doi:10.1007/BF02188219](https://doi.org/10.1007/BF02188219)
- S. Reich, Backward error analysis for numerical integrators, SIAM J. Numer. Anal. 36 (1999) 1549-1570. [doi:10.1137/S0036142997329797](https://doi.org/10.1137/S0036142997329797)
- E. Hairer, C. Lubich, G. Wanner, Geometric Numerical Integration, 2nd ed., Springer Series in Computational Mathematics 31 (2006), Chapter IX. [doi:10.1007/3-540-30666-8](https://doi.org/10.1007/3-540-30666-8)
