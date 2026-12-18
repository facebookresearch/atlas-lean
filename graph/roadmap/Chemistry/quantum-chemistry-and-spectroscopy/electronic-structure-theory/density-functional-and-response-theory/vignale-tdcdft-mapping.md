# Vignale Current-Density Mapping Theorem

For a fixed initial state, a time-analytic current density produced by one interacting system can be reproduced in a second system with any interaction by a vector potential that is unique up to gauge transformations fixing the initial state, provided the initial densities agree and the constructed series converges.

System 1 has $N$ electrons with Hamiltonian $\hat H(t)=\sum_i\tfrac12\big(\hat{\mathbf p}_i+\mathbf A(\mathbf r_i,t)\big)^2+\hat W$ in the temporal gauge (no scalar potential; a static potential energy $v_0$ is included as $-(t-t_0)\nabla v_0$ in $\mathbf A$), initial state $\Psi_0$, density $n(\mathbf r,t)$ and physical current density $\mathbf j(\mathbf r,t)=\mathbf j_p(\mathbf r,t)+n(\mathbf r,t)\mathbf A(\mathbf r,t)$, where $\mathbf j_p$ is the paramagnetic current. System 2 has $\hat H'(t)=\sum_i\tfrac12(\hat{\mathbf p}_i+\mathbf A'(\mathbf r_i,t))^2+\hat W'$ with any interaction $\hat W'$ (including $\hat W'=0$) and initial state $\Psi'_0$. Assume $\mathbf A$ is real-analytic in $t$ at $t_0$, that $n'(\mathbf r,t_0)=n(\mathbf r,t_0)=:n_0(\mathbf r)>0$ for all $\mathbf r$, and that all Taylor coefficients of the states and of the force densities in the equation of motion

$$
\partial_t\mathbf j=n\,\partial_t\mathbf A-\mathbf j\times(\nabla\times\mathbf A)+\mathbf f[\Psi,\mathbf A]
$$

exist, where $\mathbf f$ collects the kinetic stress and interaction forces and depends on $\mathbf A$ and its spatial derivatives but not on $\partial_t\mathbf A$.

**Theorem.** (a) There is exactly one formal power series $\mathbf A'(\mathbf r,t)=\sum_{k\ge0}\mathbf A'_k(\mathbf r)(t-t_0)^k$ in the temporal gauge such that the current density of system 2 agrees with $\mathbf j$ to all orders in $t-t_0$; its zeroth term is $\mathbf A'_0=\mathbf A_0+(\mathbf j_p-\mathbf j'_p)(\cdot,t_0)/n_0$. (b) If this series converges on an interval and the evolution of system 2 is analytic there, then $\mathbf j'=\mathbf j$ and $n'=n$ on that interval. (c) In a general gauge, the potentials producing $\mathbf j$ from $\Psi_0$ in a given system are unique up to gauge transformations $(\phi,\mathbf A)\mapsto(\phi-\partial_t\Lambda,\mathbf A+\nabla\Lambda)$ with $\Lambda(\mathbf r,t_0)=0$. Choosing $\hat W'=0$ gives noninteracting current-representability under the convergence hypothesis.

## Context

This theorem underpins time-dependent current-density functional theory, which is needed for magnetic perturbations and for nonadiabatic exchange-correlation effects that cannot be expressed through the density alone. Unlike the density case, each Taylor coefficient is obtained algebraically rather than by solving an elliptic equation.

## Depends on

None.

## Proof depends on

None.

## Expansion

Expand both sides of the system-2 equation of motion with $\mathbf j'$ replaced by $\mathbf j$; at order $k$ the unknown $\mathbf A'_{k+1}$ appears only through $n_0(k+1)\mathbf A'_{k+1}$, while all other terms involve $\mathbf A'_l$ with $l\le k$ and Taylor coefficients of $\Psi'$ fixed by the Schrödinger equation from those. Since $n_0>0$, division gives $\mathbf A'_{k+1}$ uniquely; the zeroth term is fixed by matching $\mathbf j$ at $t_0$. Density agreement follows from the continuity equation and $n'(t_0)=n(t_0)$. In the temporal gauge with a fixed initial state no residual gauge freedom remains, and transforming back to general gauges gives (c). Prerequisites are the many-body equation of motion for the gauge-invariant current, analytic dependence of the evolution on analytic vector potentials, and the convergence of the constructed series, which is assumed here.

## Sources

- G. Vignale, Mapping from current densities to vector potentials in time-dependent current density functional theory, Phys. Rev. B 70 (2004) 201102. [doi:10.1103/PhysRevB.70.201102](https://doi.org/10.1103/PhysRevB.70.201102)
- S. K. Ghosh and A. K. Dhara, Density-functional theory of many-electron systems subjected to time-dependent electric and magnetic fields, Phys. Rev. A 38 (1988) 1149-1158. [doi:10.1103/PhysRevA.38.1149](https://doi.org/10.1103/PhysRevA.38.1149)
