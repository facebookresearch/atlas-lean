# Burridge–Knopoff elastodynamic representation theorem

The displacement in an elastic body is expressed exactly through its body forces, boundary data and the elastodynamic Green's tensor; a displacement discontinuity across a fault radiates like an equivalent distribution of force couples.

Let $V\subset\mathbb{R}^3$ be a bounded Lipschitz domain with boundary $S$ and outward unit normal $n$. Let the density $\rho\in C^1(\overline V)$ be positive, and let the elastic tensor $c_{ijkl}\in C^1(\overline V)$ satisfy $c_{ijkl}=c_{jikl}=c_{klij}$ and be positive definite on symmetric matrices. For a body force $f$, a displacement $u$ solves

$$\rho\,\partial_t^2u_i-\partial_j(c_{ijkl}\,\partial_lu_k)=f_i\quad\text{in}\quad V\times\mathbb{R},$$

with traction $T_i(u,n)=c_{ijkl}n_j\partial_lu_k$. Assume $u$ and $f$ are sufficiently regular and vanish for $t<t_0$. Let $G_{in}(x,t;\xi,\tau)$ be the causal Green's tensor: the $i$-th displacement component at $(x,t)$ due to the force $\delta_{in}\delta(x-\xi)\delta(t-\tau)$, vanishing for $t<\tau$ and satisfying a fixed homogeneous boundary condition on $S$. It obeys the reciprocity $G_{in}(x,t;\xi,\tau)=G_{ni}(\xi,t;x,\tau)$ and depends on $t,\tau$ only through $t-\tau$.

1. (Representation theorem; Betti reciprocity) For $x\in V$,

    $$u_n(x,t)=\int_{-\infty}^{\infty}\!\!\int_Vf_i(\xi,\tau)\,G_{in}(\xi,t-\tau;x,0)\,dV(\xi)\,d\tau+\int_{-\infty}^{\infty}\!\!\int_S\Big[G_{in}(\xi,t-\tau;x,0)\,T_i(u(\xi,\tau),n)-u_i(\xi,\tau)\,c_{ijkl}n_j\,\partial_{\xi_l}G_{kn}(\xi,t-\tau;x,0)\Big]dS(\xi)\,d\tau.$$

2. (Dislocation sources) Let $\Sigma\subset V$ be an oriented Lipschitz surface with unit normal $\nu$ pointing from its $-$ side to its $+$ side. Suppose $f=0$, $u$ solves the equation in $V\setminus\Sigma$, the traction $T(u,\nu)$ is continuous across $\Sigma$ while $u$ has the jump $[u]=u^+-u^-$, and $u$ and $G$ satisfy the same homogeneous boundary condition on $S$. Then

    $$u_n(x,t)=\int_{-\infty}^{\infty}\!\!\int_\Sigma[u_i]\,(\xi,\tau)\,c_{ijpq}(\xi)\,\nu_j\,\partial_{\xi_q}G_{np}(x,t-\tau;\xi,0)\,d\Sigma(\xi)\,d\tau.$$

3. (Equivalent body forces) The same field is radiated in the unfaulted body by the distributed force

    $$f_p(\eta,\tau)=-\int_\Sigma[u_i]\,(\xi,\tau)\,c_{ijpq}(\xi)\,\nu_j\,\partial_{\eta_q}\delta(\eta-\xi)\,d\Sigma(\xi),$$

    a surface density of force couples with moment density $m_{pq}=[u_i]\nu_jc_{ijpq}$. For an isotropic medium with Lamé parameters $\lambda,\mu$,

    $$m_{pq}=\lambda\,[u_k]\nu_k\,\delta_{pq}+\mu\big([u_p]\nu_q+[u_q]\nu_p\big).$$

## Depends on

- [Navier–Cauchy equation of isotropic elastodynamics](../../../Physics/elasticity-and-structures/linear-elastostatics/navier-cauchy-equation-of-isotropic-elastodynamics.md)

## Proof depends on

- [Navier–Cauchy equation of isotropic elastodynamics](../../../Physics/elasticity-and-structures/linear-elastostatics/navier-cauchy-equation-of-isotropic-elastodynamics.md)

## Sources

- R. Burridge and L. Knopoff, Body force equivalents for seismic dislocations, *Bulletin of the Seismological Society of America* 54(6A) (1964), pp. 1875–1888, [DOI:10.1785/bssa05406a1875](https://doi.org/10.1785/bssa05406a1875), credited for items 2 and 3, as presented in K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002), §3.1, pp. 38–42, and §3.3, pp. 49–53 (not read; unverified).
- K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002), §§2.3–2.5, pp. 24–30, for item 1, and §3.1, pp. 38–42, and §3.3, pp. 49–53, for items 2 and 3 (not read; unverified).
