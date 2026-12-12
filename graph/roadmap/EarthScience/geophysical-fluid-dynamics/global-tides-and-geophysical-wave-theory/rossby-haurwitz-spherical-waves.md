# Rossby–Haurwitz spherical wave theorem

Every stream function consisting of a solid-body rotation plus a spherical harmonic of a single degree is an exact, finite-amplitude solution of the barotropic vorticity equation on a rotating sphere that rotates rigidly in longitude.

## Statement

Let the sphere have radius $a>0$ and rotate with angular velocity $\Omega>0$. Use longitude $\lambda\in[0,2\pi)$ and $\mu=\sin\varphi\in(-1,1)$, where $\varphi$ is latitude, and let $\Delta$ be the Laplace–Beltrami operator of the sphere of radius $a$. For a smooth stream function $\psi(\lambda,\mu,t)$ the horizontal velocity is $\mathbf{u}=\hat{\mathbf{k}}\times\nabla\psi$, the relative vorticity is $\zeta=\Delta\psi$, and the Coriolis parameter is $f=2\Omega\mu$. The barotropic (non-divergent) vorticity equation is

$$
\partial_t\Delta\psi+J(\psi,\Delta\psi+2\Omega\mu)=0,\qquad J(A,B)=\frac{1}{a^2}\left(\partial_\lambda A\,\partial_\mu B-\partial_\mu A\,\partial_\lambda B\right).
$$

Fix an integer $n\ge 1$, a real constant $\omega_0$, and a real-valued spherical harmonic $Y$ of degree $n$, that is, a real finite linear combination of $P_n^{m}(\mu)\cos(m\lambda)$ and $P_n^{m}(\mu)\sin(m\lambda)$ with $0\le m\le n$, of arbitrary amplitude. Then

$$
\psi(\lambda,\mu,t)=-a^2\omega_0\,\mu+Y(\lambda-\nu t,\mu),\qquad \nu=\frac{n(n+1)\,\omega_0-2(\Omega+\omega_0)}{n(n+1)},
$$

is a smooth solution of the barotropic vorticity equation for all $t\in\mathbb{R}$. In particular, for $\omega_0=0$ and $Y=P_n^m(\mu)\cos(m\lambda)$ with $m\ge 1$, the solution is the traveling wave $P_n^m(\mu)\cos(m\lambda-\omega t)$ with frequency

$$
\omega=-\frac{2\Omega m}{n(n+1)},
$$

so its phase propagates westward with angular speed $2\Omega/[n(n+1)]$ independently of the amplitude. The nonlinear advection term vanishes identically on these solutions because $J(Y,\Delta Y)=0$ when $\Delta Y=-n(n+1)a^{-2}Y$.

## Depends on

- [Rossby wave dispersion relation](../rossby-waves/rossby-dispersion-iff.md)

## Proof depends on

None.

## Sources

- B. Haurwitz, The motion of atmospheric disturbances on the spherical earth, Journal of Marine Research 3 (1940).
- C.-G. Rossby and collaborators, Relation between variations in the intensity of the zonal circulation of the atmosphere and the displacements of the semi-permanent centers of action, Journal of Marine Research 2 (1939).
- G. K. Vallis, Atmospheric and Oceanic Fluid Dynamics, 2nd ed., Cambridge University Press, 2017.
