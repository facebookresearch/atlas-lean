# Backus–Mulcahy indigenous source and double-couple moment tensor

An internal (indigenous) seismic source acts as the divergence of a symmetric stress glut, so it exerts no net force or torque. Its radiation at long period is that of a symmetric moment tensor, which for shear slip on a fault is a double couple of scalar moment $M_0=\mu\bar DA$.

Let an elastic body with density $\rho$ and elastic tensor $c_{ijkl}$, with the symmetries of the representation theorem, experience a true stress $\sigma_{ij}$ (symmetric) with no external body force, so $\rho\,\partial_t^2u_i=\partial_j\sigma_{ij}$. Let $\tau_{ij}=c_{ijkl}\partial_lu_k$ be the stress predicted by linear elasticity, and define the stress glut $\Gamma_{ij}=\tau_{ij}-\sigma_{ij}$. Assume that $\Gamma$ is symmetric and that, for each time, it is supported in a compact source region $V_s$.

1. (Equivalent force) The displacement satisfies the linear elastic equation with body force $f_i=-\partial_j\Gamma_{ij}$ (in the distributional sense). Hence

    $$\int f_i\,dV=0,\qquad \int\varepsilon_{kij}\,x_if_j\,dV=0,$$

    so an indigenous source exerts zero net force and zero net torque.

2. (Exact radiation and moment tensor) With the Green's tensor $G_{np}$,

    $$u_n(x,t)=\int_{-\infty}^{\infty}\!\!\int_{V_s}\Gamma_{pq}(\xi,\tau)\,\partial_{\xi_q}G_{np}(x,t-\tau;\xi,0)\,dV(\xi)\,d\tau.$$

    Define the symmetric moment tensor $M_{pq}(t)=\int_{V_s}\Gamma_{pq}(\xi,t)\,dV(\xi)$. If $V_s$ lies in the closed ball $B$ of radius $\ell$ about $\xi_0$ and $x\notin B$, then

    $$u_n(x,t)=\int_{-\infty}^{\infty}M_{pq}(\tau)\,\partial_{\xi_q}G_{np}(x,t-\tau;\xi_0,0)\,d\tau+R_n(x,t),$$

    where $|R_n|$ is at most $\ell$ times the supremum over $B$ of the second $\xi$-derivatives of $G$ (time-convolved) times $\int|\Gamma|\,dV$. This is the point-source approximation, valid when $\ell$ is small compared with the wavelengths considered.

3. (Double couple) Let the medium be isotropic with shear modulus $\mu$ near a plane fault patch $\Sigma$ of area $A$, unit normal $\nu$ and tangential slip $[u]=D(\xi)\,s$, where $s\perp\nu$ is a fixed unit vector and $D\ge0$. Then $\Gamma_{pq}=\mu D(s_p\nu_q+s_q\nu_p)\,\delta_\Sigma$, and

    $$M=M_0\,(s\,\nu^{\mathsf T}+\nu\,s^{\mathsf T}),\qquad M_0=\mu\int_\Sigma D\,d\Sigma=\mu\bar DA.$$

    $M$ is trace-free with eigenvalues $M_0,0,-M_0$ and eigenvectors $(s+\nu)/\sqrt2$ (tension axis), $s\times\nu$ (null axis) and $(\nu-s)/\sqrt2$ (pressure axis). It is unchanged under exchanging $s$ and $\nu$, so the moment tensor determines the fault plane only up to its auxiliary plane.

## Depends on

- [Burridge–Knopoff elastodynamic representation theorem](burridge-knopoff-elastodynamic-representation.md)
- [Moment magnitude of an earthquake](../moment-magnitude-of-earthquakes/moment-magnitude.md)

## Proof depends on

- [Burridge–Knopoff elastodynamic representation theorem](burridge-knopoff-elastodynamic-representation.md)

## Sources

- G. Backus and M. Mulcahy, Moment tensors and other phenomenological descriptions of seismic sources I. Continuous displacements, *Geophysical Journal of the Royal Astronomical Society* 46 (1976), pp. 341–361, [DOI:10.1111/j.1365-246x.1976.tb04162.x](https://doi.org/10.1111/j.1365-246x.1976.tb04162.x), credited for indigenous sources and stress glut (items 1 and 2), as presented in F. A. Dahlen and J. Tromp, *Theoretical Global Seismology*, Princeton University Press (1998), [DOI:10.1515/9780691216157](https://doi.org/10.1515/9780691216157), Chapter 5 (Seismic Source Representation), pp. 146–192, and (for item 2) K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002), §3.3, pp. 49–53 (not read; unverified).
- G. Backus and M. Mulcahy, Moment tensors and other phenomenological descriptions of seismic sources II. Discontinuous displacements, *Geophysical Journal of the Royal Astronomical Society* 47 (1976), pp. 301–329, [DOI:10.1111/j.1365-246x.1976.tb01275.x](https://doi.org/10.1111/j.1365-246x.1976.tb01275.x), credited for the shear-dislocation double-couple decomposition in item 3, as presented in K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002), §3.3, pp. 49–53, Box 3.3, p. 54, and §4.5, pp. 101–113 (not read; unverified).
- K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002), §3.3, pp. 49–53, and Box 3.3, p. 54, for items 2 and 3, and §4.5, pp. 101–113, for the principal axes in item 3 (not read; unverified).
