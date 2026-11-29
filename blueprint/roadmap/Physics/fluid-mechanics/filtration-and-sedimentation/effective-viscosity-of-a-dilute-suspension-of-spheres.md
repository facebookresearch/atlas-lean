# Effective viscosity of a dilute suspension of rigid spheres

A force-free, torque-free rigid sphere in a slow straining flow carries the stresslet $\tfrac{20\pi}{3}\eta a^3E$. Summed over a dilute suspension at volume fraction $\phi$, this makes the suspension shear like a liquid of viscosity $\eta(1+\tfrac52\phi)$ to first order in $\phi$.

**Single sphere.** Let $\eta>0$, $a>0$ and let $E$ be a real symmetric $3\times3$ matrix with $\operatorname{tr}E=0$. Let $\Omega=\{x\in\mathbb R^3:|x|>a\}$ and $n=x/a$ on $|x|=a$ (the normal pointing into the liquid). Consider velocity $u$ and pressure $p$, smooth on the closure of $\Omega$, with

$$\eta\,\Delta u=\nabla p,\qquad \nabla\cdot u=0\quad\text{in }\Omega,$$

$u(x)=U+W\times x$ on $|x|=a$ for some constant vectors $U,W$ (rigid motion, no slip), $u(x)-Ex\to0$ and $p(x)\to0$ as $|x|\to\infty$, and with zero hydrodynamic force and torque on the sphere,

$$\int_{|x|=a}\sigma n\,dS=0,\qquad \int_{|x|=a}x\times\sigma n\,dS=0,\qquad \sigma=-pI+\eta(\nabla u+\nabla u^{\mathsf T}).$$

Then the solution is unique, $U=W=0$, and the stresslet

$$S=\int_{|x|=a}\Big(\tfrac12\big(x\,(\sigma n)^{\mathsf T}+(\sigma n)\,x^{\mathsf T}\big)-\tfrac13\,(x\cdot\sigma n)\,I\Big)\,dS$$

equals

$$S=\frac{20\pi}{3}\,\eta\,a^3E .$$

**Dilute suspension.** Suppose spheres of radius $a$ are dispersed with number density $\nu$ in the liquid, the flow is at zero Reynolds number, and the spheres are far enough apart that each sees the imposed rate of strain $E$ undisturbed (interactions are of higher order in $\phi$). Then the volume-averaged deviatoric stress is $2\eta E+\nu S$, and with $\phi=\tfrac43\pi a^3\nu$,

$$2\eta E+\nu S=2\eta\Big(1+\frac52\,\phi\Big)E,$$

so the effective viscosity is $\eta_{\mathrm{eff}}=\eta(1+\tfrac52\phi)+o(\phi)$ as $\phi\to0$. Einstein's 1906 calculation gave the coefficient $1$ in place of $\tfrac52$; he published the correction in 1911.

## Depends on

None.

## Proof depends on

None.

## Expansion

The disturbance solution is explicit: with $r=|x|$,

$$u=Ex\Big(1-\frac{a^5}{r^5}\Big)-\frac52\,(x\cdot Ex)\,x\Big(\frac{a^3}{r^5}-\frac{a^5}{r^7}\Big),\qquad p=-5\eta a^3\,\frac{x\cdot Ex}{r^5}.$$

It vanishes on the sphere, is divergence free and solves the Stokes equations; uniqueness follows from the energy identity for the difference of two solutions, whose dissipation must vanish, leaving a rigid motion that the decay condition kills. The force vanishes by parity ($u$ is odd and $p$ even in $x$, so $\sigma n$ is odd on the sphere); the torque vanishes because it depends linearly and rotation-covariantly on $E$, so its components are a multiple of $\epsilon_{ijk}E_{jk}$, which is zero for symmetric $E$. The stresslet is read off from the $r^{-2}$ term of $u$: the stresslet-dipole field $-\tfrac{3}{8\pi\eta}\,x\,(x\cdot Sx)/r^5$ matches $-\tfrac52 a^3x(x\cdot Ex)/r^5$ exactly when $S=\tfrac{20\pi}3\eta a^3E$. The averaging step is Batchelor's bulk-stress formula; Einstein reached the same coefficient by computing the extra viscous dissipation caused by one sphere. A rigorous derivation of the first-order law for suspensions of many spheres is in Haines and Mazzucato.

## Sources

- A. Einstein, Eine neue Bestimmung der Moleküldimensionen, *Annalen der Physik* 324 (1906) 289–306, [doi:10.1002/andp.19063240204](https://doi.org/10.1002/andp.19063240204).
- A. Einstein, Berichtigung zu meiner Arbeit: „Eine neue Bestimmung der Moleküldimensionen“, *Annalen der Physik* 339 (1911) 591–592, [doi:10.1002/andp.19113390313](https://doi.org/10.1002/andp.19113390313).
- G. K. Batchelor, The stress system in a suspension of force-free particles, *Journal of Fluid Mechanics* 41 (1970) 545–570, [doi:10.1017/S0022112070000745](https://doi.org/10.1017/S0022112070000745).
- B. M. Haines and A. L. Mazzucato, A proof of Einstein's effective viscosity for a dilute suspension of spheres, *SIAM Journal on Mathematical Analysis* 44 (2012) 2120–2145, [doi:10.1137/100810319](https://doi.org/10.1137/100810319).
