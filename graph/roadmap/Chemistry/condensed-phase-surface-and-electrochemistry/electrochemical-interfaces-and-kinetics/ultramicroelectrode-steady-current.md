# Steady-State Diffusion Current at Spherical and Disk Ultramicroelectrodes

Diffusion-limited current at a sphere is a Cottrell term plus an exact steady term proportional to the radius, and at an inlaid disk the steady current solves Weber's mixed boundary-value problem exactly, giving four times the Faraday constant, diffusion coefficient, concentration and radius.

Let $D>0$, bulk concentration $c^*>0$, $n\ge1$ electrons, and $F$ the Faraday constant.

1. (Sphere.) Let $r_0>0$ and let $c(r,t)$, $r\ge r_0$, be the bounded solution of $\partial_tc=D\,r^{-2}\partial_r(r^2\partial_rc)$ with $c(r,0)=c^*$, $c(r_0,t)=0$ for $t>0$ and $c\to c^*$ as $r\to\infty$. Then

    $$
    c(r,t)=c^*\left[1-\frac{r_0}{r}\operatorname{erfc}\!\left(\frac{r-r_0}{2\sqrt{Dt}}\right)\right],\qquad i(t)=nFADc^*\left[\frac{1}{\sqrt{\pi Dt}}+\frac{1}{r_0}\right],
    $$

    with $A=4\pi r_0^2$, so $i(t)\to4\pi nFDc^*r_0$ as $t\to\infty$.

2. (Inlaid disk, steady state.) In cylindrical coordinates $(r,z)$ with $z\ge0$, let $c$ be the bounded solution of $\Delta c=0$ in $z>0$ with $c=0$ on the disk $\{z=0,\ r<a\}$ ($a>0$), $\partial_zc=0$ on $\{z=0,\ r>a\}$, and $c\to c^*$ at infinity. Then

$$
c(r,z)=c^*\left[1-\frac{2}{\pi}\arcsin\!\left(\frac{2a}{\sqrt{(r-a)^2+z^2}+\sqrt{(r+a)^2+z^2}}\right)\right],
$$

the flux density on the disk is $D\,\partial_zc(r,0)=\frac{2Dc^*}{\pi\sqrt{a^2-r^2}}$ for $0\le r<a$, and the steady-state current is

$$
i_{ss}=nF\int_0^a2\pi r\,D\,\partial_zc(r,0)\,dr=4nFDc^*a.
$$

The transient disk current is often summarized by the Shoup–Szabo interpolation $i(t)=4nFDc^*a\,f(\tau)$, $\tau=4Dt/a^2$, $f(\tau)\approx0.7854+0.8862\,\tau^{-1/2}+0.2146\,e^{-0.7823\,\tau^{-1/2}}$, a numerical fit with small relative error that is not part of the exact statement.

## Context

These results underlie ultramicroelectrode voltammetry: steady currents independent of time and scan rate make microelectrodes precise probes of diffusion coefficients, concentrations and fast kinetics.

## Depends on

None.

## Proof depends on

None.

## Expansion

For the sphere, $w=r(c^*-c)$ solves the one-dimensional heat equation on $r>r_0$ with $w(r_0,t)=r_0c^*$ and zero initial data, whose bounded solution is $r_0c^*\operatorname{erfc}((r-r_0)/(2\sqrt{Dt}))$; differentiating at $r_0$ gives the flux $Dc^*(1/r_0+1/\sqrt{\pi Dt})$. For the disk, Weber's solution is verified in oblate spheroidal coordinates, where the problem becomes one-dimensional: on the disk the denominator equals $2a$, giving $c=0$, and off the disk it equals $2r$, the function is even in $z$ and smooth there, so $\partial_zc=0$. The flux density follows by differentiation at $z=0^+$, and $\int_0^ar(a^2-r^2)^{-1/2}dr=a$ gives $i_{ss}$. Prerequisites: uniqueness of bounded solutions of the mixed problem (via the maximum principle with the edge singularity), oblate spheroidal coordinates, and the erfc solution of the half-line heat problem; the interpolation's error bound is a numerical statement only.

## Sources

- [D. Shoup, A. Szabo, Chronoamperometric current at finite disk electrodes, J. Electroanal. Chem. 140 (1982) 237–245](https://doi.org/10.1016/0022-0728%2882%2985171-1)
