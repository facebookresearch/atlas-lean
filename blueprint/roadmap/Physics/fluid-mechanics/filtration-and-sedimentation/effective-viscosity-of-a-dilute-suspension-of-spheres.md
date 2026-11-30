# Effective viscosity of a dilute suspension of rigid spheres

A force-free, torque-free rigid sphere held in a slow pure straining flow carries the stresslet $\tfrac{20\pi}{3}\eta a^3E$. If a suspension's mean stress is the liquid's plus the number density times this stresslet, its effective viscosity is exactly $\eta(1+\tfrac52\phi)$.

**Single sphere.** Let $\eta>0$, $a>0$ and let $E$ be a real symmetric $3\times3$ matrix with $\operatorname{tr}E=0$. Let $\Omega=\{x\in\mathbb R^3:|x|>a\}$ and $n=x/a$ on $|x|=a$ (the normal pointing into the liquid). Consider velocity $u$ and pressure $p$, smooth on the closure of $\Omega$, with

$$\eta\,\Delta u=\nabla p,\qquad \nabla\cdot u=0\quad\text{in }\Omega,$$

$u(x)=U+W\times x$ on $|x|=a$ for some constant vectors $U,W$ (rigid motion, no slip), $u(x)-Ex\to0$ and $p(x)\to0$ as $|x|\to\infty$, and with zero hydrodynamic force and torque on the sphere,

$$\int_{|x|=a}\sigma n\,dS=0,\qquad \int_{|x|=a}x\times\sigma n\,dS=0,\qquad \sigma=-pI+\eta(\nabla u+\nabla u^{\mathsf T}).$$

Then the solution is unique, $U=W=0$, and the stresslet

$$S=\int_{|x|=a}\Big(\tfrac12\big(x\,(\sigma n)^{\mathsf T}+(\sigma n)\,x^{\mathsf T}\big)-\tfrac13\,(x\cdot\sigma n)\,I\Big)\,dS$$

equals

$$S=\frac{20\pi}{3}\,\eta\,a^3E .$$

**Dilute closure.** Let $E\ne0$, $\nu\ge0$ and $\phi=\tfrac43\pi a^3\nu$. For a suspension of such spheres at number density $\nu$ under the imposed mean rate of strain $E$, call $\eta_{\mathrm{eff}}$ its effective viscosity when its volume-averaged deviatoric stress is $\Sigma'=2\eta_{\mathrm{eff}}E$. Assume the dilute closure

$$\Sigma'=2\eta E+\nu S,$$

that is, the bulk stress of a suspension of force-free particles with every particle stresslet replaced by the isolated-sphere value $S$ above. Then

$$\eta_{\mathrm{eff}}=\eta\Big(1+\frac52\,\phi\Big).$$

The closure is a modelling assumption that neglects interactions between spheres; it is not derived here. For an infinite periodic cubic array, a first-order law with an interaction-error bound is stated in [First-order effective viscosity of a cubic array of spheres](first-order-effective-viscosity-of-a-cubic-array-of-spheres.md).

## Depends on

None.

## Proof depends on

None.

## Expansion

The disturbance solution is explicit: with $r=|x|$,

$$u=Ex\Big(1-\frac{a^5}{r^5}\Big)-\frac52\,(x\cdot Ex)\,x\Big(\frac{a^3}{r^5}-\frac{a^5}{r^7}\Big),\qquad p=-5\eta a^3\,\frac{x\cdot Ex}{r^5}.$$

This is the single-sphere solution of Haines and Mazzucato, eqs. (3.3)–(3.5) (arXiv version). It vanishes on the sphere, is divergence free and solves the Stokes equations. Duerinckx and Gloria, eq. (1.5), state that the force-free, torque-free single-particle problem has a unique decaying solution. Uniqueness follows from the energy identity for the difference of two solutions: its dissipation equals the work of the force and torque, which vanish, so it is a rigid motion, and the decay condition makes it zero. The force vanishes by parity ($u$ is odd and $p$ even in $x$, so $\sigma n$ is odd on the sphere). The torque vanishes because it depends linearly and rotation-covariantly on $E$, so its components are a multiple of $\epsilon_{ijk}E_{jk}$, which is zero for symmetric $E$. The stresslet is read off from the $r^{-2}$ term of $u$: the stresslet field $-\tfrac{3}{8\pi\eta}\,x\,(x\cdot Sx)/r^5$ matches $-\tfrac52 a^3x(x\cdot Ex)/r^5$ exactly when $S=\tfrac{20\pi}3\eta a^3E$. The closure step is then the identity $2\eta E+\nu\cdot\tfrac{20\pi}{3}\eta a^3E=2\eta(1+\tfrac52\phi)E$.

Einstein's 1906 calculation reached the effective viscosity through the extra viscous dissipation caused by one isolated sphere, and his 1911 note corrects a calculation error in that paper; Duerinckx and Gloria recount this history (Section 1.1) and redo the single-sphere computation of the coefficient $\tfrac52$ (Section 2.6). Haines and Mazzucato's introduction surveys the later formal and rigorous work.

## Sources

- A. Einstein, Eine neue Bestimmung der Moleküldimensionen, *Annalen der Physik* 324 (1906) 289–306, [doi:10.1002/andp.19063240204](https://doi.org/10.1002/andp.19063240204).
- A. Einstein, Berichtigung zu meiner Arbeit: „Eine neue Bestimmung der Moleküldimensionen“, *Annalen der Physik* 339 (1911) 591–592, [doi:10.1002/andp.19113390313](https://doi.org/10.1002/andp.19113390313).
- G. K. Batchelor, The stress system in a suspension of force-free particles, *Journal of Fluid Mechanics* 41 (1970) 545–570, [doi:10.1017/S0022112070000745](https://doi.org/10.1017/S0022112070000745).
- B. M. Haines and A. L. Mazzucato, A proof of Einstein's effective viscosity for a dilute suspension of spheres, *SIAM Journal on Mathematical Analysis* 44 (2012) 2120–2145, [doi:10.1137/100810319](https://doi.org/10.1137/100810319); open version [arXiv:1104.1102v1](https://arxiv.org/abs/1104.1102v1), Section 1 and eqs. (3.3)–(3.5).
- M. Duerinckx and A. Gloria, *On Einstein's Effective Viscosity Formula*, Memoirs of the European Mathematical Society, EMS Press (2023), [doi:10.4171/MEMS/7](https://doi.org/10.4171/MEMS/7); open version [arXiv:2008.03837v3](https://arxiv.org/abs/2008.03837v3), Sections 1.1 and 2.6 and eq. (1.5).
