# Rossby–Haurwitz spherical waves

Haurwitz (1940) states that the nonlinear barotropic vorticity equation on a rotating sphere admits exact propagating wave solutions built from spherical harmonics of a single total degree, with an angular phase speed set by the degree and the solid-body rotation; without background flow the nonzonal waves travel westward.

Let $S^2_a$ be the sphere of radius $a > 0$ rotating at angular rate $\Omega > 0$, with latitude $\phi \in [-\pi/2, \pi/2]$, longitude $\lambda \in \mathbb{R}/2\pi\mathbb{Z}$, and Laplace–Beltrami operator $\nabla^2$ on $S^2_a$. Consider the inviscid nondivergent barotropic vorticity equation for the streamfunction $\psi(\lambda, \phi, t)$,

$$
\partial_t(\nabla^2\psi) + J_{S^2_a}(\psi, \nabla^2\psi + 2\Omega\sin\phi) = 0,
$$

where $J_{S^2_a}(A, B) = (a^2\cos\phi)^{-1}(\partial_\lambda A\,\partial_\phi B - \partial_\phi A\,\partial_\lambda B)$. Fix an integer $n \ge 1$, a solid-body zonal angular velocity $\omega_0 \in \mathbb{R}$, and a real spherical harmonic $Y_n(\lambda, \phi) = \sum_{m=0}^{n} (A_m\cos(m\lambda) + B_m\sin(m\lambda))\,P_n^m(\sin\phi)$ of degree $n$ with $A_m, B_m \in \mathbb{R}$ (so $a^2\nabla^2 Y_n = -n(n+1)Y_n$). Haurwitz (1940, Section 2, eq. (11)), Pedlosky (1987, Section 3.25) and Vallis (2017, Section 6.4.4) state that

$$
\psi(\lambda, \phi, t) = -a^2\omega_0\sin\phi + Y_n(\lambda - \nu t, \phi)
$$

is an exact finite-amplitude solution of the nonlinear barotropic vorticity equation for all $t \in \mathbb{R}$ when the angular drift rate $\nu$ satisfies the Rossby–Haurwitz dispersion relation

$$
\nu = \omega_0 - \frac{2(\Omega + \omega_0)}{n(n+1)}.
$$

In particular, they state that in a resting atmosphere ($\omega_0 = 0$) every degree-$n$ spherical harmonic of zonal wavenumber $m \ge 1$ propagates strictly westward at angular speed $2\Omega / [n(n+1)]$, independently of $m$ and of its amplitude. A zonal harmonic ($m = 0$) does not depend on $\lambda$ and is steady, and for $\omega_0 \ne 0$ the drift $\nu$ can also be eastward.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. Haurwitz, *The motion of atmospheric disturbances on the spherical earth*, J. Mar. Res. 3(3) (1940), 254–267, Section 2, eq. (11) (not read; unverified).
- J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987), [DOI:10.1007/978-1-4612-4650-3](https://doi.org/10.1007/978-1-4612-4650-3), Section 3.25 (not read; unverified).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417), Section 6.4.4 (not read; unverified).
