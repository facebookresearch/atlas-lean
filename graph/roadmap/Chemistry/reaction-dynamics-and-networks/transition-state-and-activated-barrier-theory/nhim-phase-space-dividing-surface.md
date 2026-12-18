# Wiggins–Uzer–Jaffé NHIM Phase-Space Dividing Surface Theorem

Near an index-one saddle of an $n$-degree-of-freedom Hamiltonian and at energies slightly above it, a normally hyperbolic invariant sphere $S^{2n-3}$ bounds a dividing sphere $S^{2n-2}$ in the energy surface that reactive trajectories cross exactly once, so local transition-state theory on it is exact.

Let $n\ge 2$ and let $H\in C^{\infty}(\mathbb{R}^{2n})$ with the standard symplectic form $\omega=\sum_{i=1}^{n}dp_i\wedge dq_i$. Let $z_0$ be an equilibrium with $H(z_0)=E_0$ whose linearization has eigenvalues $\pm\lambda$ with $\lambda>0$ and $\pm i\omega_k$ with $\omega_k>0$ for $k=2,\dots,n$ (a saddle $\times$ centre$^{n-1}$ equilibrium, the phase-space image of an index-one saddle of a potential). For an energy $E$ let $\Sigma_E=H^{-1}(E)$.

Theorem. There exist a neighbourhood $U$ of $z_0$ and $\varepsilon>0$ such that for every $E\in(E_0,E_0+\varepsilon)$:

1. $\Sigma_E\cap U$ contains a compact invariant submanifold $M_E$ diffeomorphic to $S^{2n-3}$ that is normally hyperbolic within $\Sigma_E$.
2. The local stable and unstable manifolds $W^s(M_E)$ and $W^u(M_E)$ have dimension $2n-2$ (codimension one in $\Sigma_E$); each consists of two branches diffeomorphic to $S^{2n-3}\times\mathbb{R}$, and within $U$ the trajectories that pass from the reactant side to the product side are exactly those inside the tube bounded by the corresponding branches.
3. There is a submanifold $D_E\subset\Sigma_E\cap U$ diffeomorphic to $S^{2n-2}$ containing $M_E$ as an equator; the two open hemispheres $D_E^{f}$ and $D_E^{b}$ are everywhere transverse to the Hamiltonian vector field, crossed only in the forward and only in the backward direction respectively, and every trajectory segment contained in $U$ meets $D_E$ at most once.
4. The forward flux through $D_E$ equals $\int_{D_E^{f}}\omega^{n-1}/(n-1)!$, and by Stokes's theorem it equals $\int_{M_E}\alpha\wedge\omega^{n-2}/(n-1)!$ with $\alpha=\sum_ip_i\,dq_i$; it therefore depends only on $M_E$. For $n=2$, $M_E$ is the Lyapunov periodic orbit and the flux is its action $\oint_{M_E}p\,dq$.

Explicitly, if $(q_1,p_1)$ are hyperbolic and $(q_k,p_k)$, $k\ge 2$, elliptic normal-form coordinates in which $H=E_0+\lambda q_1p_1+\sum_{k\ge 2}\tfrac{\omega_k}{2}(q_k^2+p_k^2)+\text{higher order}$, then to quadratic order $M_E=\Sigma_E\cap\{q_1=p_1=0\}$ and $D_E=\Sigma_E\cap\{q_1=p_1\}$; under nonresonance conditions on $(\omega_2,\dots,\omega_n)$ up to order $N$, the Birkhoff normal form of order $N$ constructs $M_E$ and $D_E$ with error of order $N+1$.

## Context

This theorem places the transition state in phase space rather than configuration space: the dividing surface is anchored on an invariant manifold, so recrossing is eliminated locally for any number of degrees of freedom. It generalizes the periodic-orbit dividing surface of two-degree-of-freedom systems and is the basis of modern geometric reaction dynamics.

## Depends on

None.

## Proof depends on

None.

## Expansion

In the quadratic normal form the sets $\{q_1=p_1=0\}\cap\Sigma_E$ and $\{q_1=p_1\}\cap\Sigma_E$ are the spheres $\sum_k\frac{\omega_k}{2}(q_k^2+p_k^2)=E-E_0$ and $\lambda q_1^2+\sum_k\frac{\omega_k}{2}(q_k^2+p_k^2)=E-E_0$, invariance and transversality follow from $\dot q_1=\lambda q_1$, $\dot p_1=-\lambda p_1$, and the flux identity follows from $\omega=d\alpha$. Persistence for the full Hamiltonian uses the conservation of the action $q_1p_1$ to all orders in the normal form, or Fenichel-type persistence of normally hyperbolic invariant manifolds after rescaling the neighbourhood with $E-E_0$, and transversality of the hemispheres is preserved by small perturbation. Prerequisites are the Birkhoff (or Moser) normal form at a saddle–centre equilibrium, persistence theorems for normally hyperbolic invariant manifolds and their stable and unstable manifolds, the restriction of the symplectic flux form to a hypersurface of an energy shell, and Stokes's theorem on manifolds with boundary.

## Sources

- T. Uzer, C. Jaffé, J. Palacián, P. Yanguas and S. Wiggins, The geometry of reaction dynamics, Nonlinearity 15 (2002) 957–992. [doi:10.1088/0951-7715/15/4/301](https://doi.org/10.1088/0951-7715/15/4/301)
- S. Wiggins, L. Wiesenfeld, C. Jaffé and T. Uzer, Impenetrable barriers in phase-space, Phys. Rev. Lett. 86 (2001) 5478–5481. [doi:10.1103/physrevlett.86.5478](https://doi.org/10.1103/physrevlett.86.5478)
