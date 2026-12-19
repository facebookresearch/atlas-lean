# Spherical spectral conservation of energy and squared vorticity

**Theorem (Fjortoft, § I, pp. 225–226, equations (1)–(14)).** Consider an isolated, homogeneous, inviscid, nondivergent flow on the whole sphere $S_R$ of radius $R>0$, described in a nonrotating frame. Let $t$ range over a time interval, let $\mathbf k$ be the outward unit normal, and let $\psi$ be a single-valued streamfunction. Write $\nabla_S$ for the surface gradient and $\Delta_S$ for the spherical Laplacian. The tangential velocity is $\mathbf V=-\nabla_S\psi\times\mathbf k$, and its normal vorticity is $\zeta=\Delta_S\psi$. The absolute motion obeys the inviscid Euler equation and its vorticity equation:

$$\partial_t\mathbf V+\nabla^S_{\mathbf V}\mathbf V=-\nabla_S P,\qquad \partial_t\zeta+\mathbf V\cdot\nabla_S\zeta=0.$$

Here $P$ is pressure divided by the constant density, and $\nabla^S_{\mathbf V}\mathbf V$ is the tangential covariant derivative of the velocity along itself. Assume the equations hold classically, with $\mathbf V$ and $\zeta$ continuously differentiable in time and space.

For each integer $q\ge 1$, let $\psi_q$ be the spherical harmonic component of $\psi$ of degree $q$. Write $a_q=q(q+1)/R^2$ for the eigenvalue of $-\Delta_S$ at that degree and set $H_q=\int_{S_R}a_q\psi_q^2\,dS$, where $dS$ is surface area measure. Both $E$, the kinetic energy per unit density with the factor $1/2$ omitted, and $Z$, the integrated squared vorticity, are constant in time and have the spectral representations

$$E=\int_{S_R}|\nabla_S\psi|^2\,dS=\sum_{q\ge 1}H_q,\qquad Z=\int_{S_R}(\Delta_S\psi)^2\,dS=\sum_{q\ge 1}a_qH_q.$$

In the energy balance the integrated advection and pressure terms vanish, and in the squared-vorticity balance the integrated transport term vanishes: each is a surface divergence because the velocity is nondivergent, and the sphere has no boundary. Integration by parts, the spherical Laplacian eigenvalue relation, and harmonic orthogonality give the spectral sums; the constant component contributes to neither.

## Sources

- R. Fjortoft, *On the changes in the spectral distribution of kinetic energy for twodimensional, nondivergent flow*, Tellus 5(3) (1953), 225–230, [DOI:10.3402/tellusa.v5i3.8647](https://doi.org/10.3402/tellusa.v5i3.8647), § I, pp. 225–226, equations (1)–(14).
