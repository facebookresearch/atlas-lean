# Rotational and elliptical splitting of normal modes

In a spherically symmetric Earth each free-oscillation multiplet is $(2l+1)$-fold degenerate. Slow rotation splits it, to first order, into equally spaced singlets with an explicit splitting parameter, and ellipticity together with second-order rotation adds a shift quadratic in the azimuthal order.

Let the reference Earth be a spherically symmetric, non-rotating, elastic and isotropic ball of radius $a$ with density $\rho(r)$ in hydrostatic equilibrium. Its normal modes come in multiplets labelled by overtone number $n$ and angular degree $l\ge1$, each with a single eigenfrequency $\omega_0>0$ shared by $2l+1$ singlets $m=-l,\dots,l$. The spherical harmonics $Y_{lm}$ are referred to a fixed polar axis. A spheroidal multiplet has eigenfunctions

$$s_m(r,\theta,\phi)=U(r)\,Y_{lm}(\theta,\phi)\,\hat r+V(r)\,\nabla_1Y_{lm}(\theta,\phi),$$

with $\nabla_1$ the surface gradient on the unit sphere. A toroidal multiplet has eigenfunctions $W(r)\,(-\hat r\times\nabla_1Y_{lm})$.

1. (First-order rotational splitting) Let the Earth rotate uniformly with angular velocity $\Omega$ about the polar axis. Suppose $\Omega/\omega_0$ is small and the multiplet is isolated, meaning no other multiplet coupled to it by the Coriolis force (one of the same type and degree $l$, or one of the other type, spheroidal or toroidal, of degree $l\pm1$) has a frequency within $O(\Omega)$. Then, to first order in $\Omega$, the multiplet splits into $2l+1$ singlets

    $$\omega_m=\omega_0+m\,\beta\,\Omega,\qquad m=-l,\dots,l,$$

    with splitting parameter

    $$\beta_{\mathrm{sph}}=\frac{\int_0^a\rho\,(2UV+V^2)\,r^2\,dr}{\int_0^a\rho\,(U^2+l(l+1)V^2)\,r^2\,dr},\qquad \beta_{\mathrm{tor}}=\frac{1}{l(l+1)}.$$

    The splitting comes from the Coriolis force alone, and the singlets are equally spaced.

2. (Ellipticity and second-order rotation) Let the Earth also have a small hydrostatic ellipticity of figure $\varepsilon(r)$ consistent with $\Omega$. To first order in $\varepsilon$ and second order in $\Omega$, a multiplet isolated in this sense from every multiplet coupled to it by rotation or ellipticity splits as

    $$\omega_m=\omega_0\,(1+\mathsf a+\mathsf b\,m+\mathsf c\,m^2),\qquad m=-l,\dots,l,$$

    where $\mathsf b=\beta\Omega/\omega_0$. The constants $\mathsf a$ and $\mathsf c$ are linear combinations of $\Omega^2/\omega_0^2$ and of radial integrals of $\varepsilon(r)$ against quadratic expressions in the eigenfunctions $U,V$ (or $W$) and their derivatives. In particular the ellipticity contribution is symmetric under $m\mapsto-m$, so without rotation the singlets $\pm m$ stay degenerate.

## Depends on

- [Navier–Cauchy equation of isotropic elastodynamics](../../../Physics/elasticity-and-structures/linear-elastostatics/navier-cauchy-equation-of-isotropic-elastodynamics.md)
- [The Adams–Williamson density gradient](../adams-williamson-equation/density-gradient-adams-williamson.md)

## Proof depends on

- [Navier–Cauchy equation of isotropic elastodynamics](../../../Physics/elasticity-and-structures/linear-elastostatics/navier-cauchy-equation-of-isotropic-elastodynamics.md)

## Sources

- G. Backus and F. Gilbert, The rotational splitting of the free oscillations of the Earth, *Proceedings of the National Academy of Sciences of the USA* 47 (1961), pp. 362–371, [DOI:10.1073/pnas.47.3.362](https://doi.org/10.1073/pnas.47.3.362), credited for item 1, as presented in F. A. Dahlen and J. Tromp, *Theoretical Global Seismology*, Princeton University Press (1998), [DOI:10.1515/9780691216157](https://doi.org/10.1515/9780691216157), §14.1, pp. 597–603 (not read; unverified).
- F. A. Dahlen, The normal modes of a rotating, elliptical Earth, *Geophysical Journal of the Royal Astronomical Society* 16 (1968), pp. 329–367, [DOI:10.1111/j.1365-246x.1968.tb00229.x](https://doi.org/10.1111/j.1365-246x.1968.tb00229.x), credited for item 2, as presented in F. A. Dahlen and J. Tromp, *Theoretical Global Seismology*, Princeton University Press (1998), [DOI:10.1515/9780691216157](https://doi.org/10.1515/9780691216157), §14.2, pp. 604–642 (not read; unverified).
- F. A. Dahlen and J. Tromp, *Theoretical Global Seismology*, Princeton University Press (1998), [DOI:10.1515/9780691216157](https://doi.org/10.1515/9780691216157), §14.1, pp. 597–603, and §14.2, pp. 604–642, for items 1 and 2 (not read; unverified).
