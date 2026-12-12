# Mullins–Sekerka Morphological Instability

A planar solidification front advancing by diffusion is linearly unstable to all perturbations with wavenumber below a cutoff $k_c\approx(d_0l_D)^{-1/2}$ set by the capillary length $d_0$ and diffusion length $l_D=2D/V$: long waves grow while capillarity stabilizes short ones.

Model (symmetric model). Let $D>0$ be the diffusivity, equal in solid and liquid, $d_0>0$ the capillary length and $V>0$ the front speed, with $l_D=2D/V$ and $d_0<l_D/2$. In the frame $z=Z-Vt$ moving with the front, the dimensionless undercooling field $u$ satisfies $\partial_tu-V\partial_zu=D\nabla^2u$ in each phase, the liquid occupying $z>\zeta(x,t)$; on the interface $u=-d_0\kappa$ (Gibbs–Thomson, $\kappa$ the curvature, positive for bumps into the liquid) and $V+\partial_t\zeta=D(\partial_nu_{\mathrm{solid}}-\partial_nu_{\mathrm{liquid}})$; far from the front $u\to-1$ in the liquid and $u$ stays bounded in the solid. The planar state is $\zeta=0$, $u=e^{-2z/l_D}-1$ for $z>0$ and $u=0$ for $z<0$.

Claim. In the quasi-stationary approximation, which drops $\omega u$ against the other terms in the linearized diffusion equation, a perturbation $\zeta=\epsilon e^{ikx+\omega t}$ with $k>0$ has growth rate

$$
\omega(k)=D\left[\frac{2}{l_D}\left(s(k)-\frac{1}{l_D}\right)-2d_0k^2s(k)\right],\qquad s(k)=\sqrt{l_D^{-2}+k^2}.
$$

There is a unique $k_c>0$ such that $\omega(k)>0$ for $0<k<k_c$ and $\omega(k)<0$ for $k>k_c$; it is given by $d_0l_D\,(s(k_c)^2+s(k_c)/l_D)=1$, and $k_c\sqrt{d_0l_D}\to1$ as $d_0/l_D\to0$. For $kl_D\gg1$, $\omega(k)\approx Vk\,(1-d_0l_Dk^2)$.

Sphere. For a spherical particle of radius $R$ growing by quasi-static (Laplacian) solute diffusion from a supersaturated solution with Gibbs–Thomson interface condition and no interface kinetics, the spherical-harmonic perturbation of degree $l\ge2$ grows relative to $R$ exactly when

$$
R>R^*\left[1+\frac{(l+1)(l+2)}{2}\right],
$$

where $R^*$ is the critical nucleation radius; in particular the $l=2$ mode is unstable for $R>7R^*$.

## Context

The Mullins–Sekerka instability is the origin of cellular and dendritic solidification patterns, snowflake branching and microstructure in cast alloys, and fixes the length scale against which dendrite tip selection theories are posed.

## Depends on

None.

## Proof depends on

None.

## Expansion

Linearizing about the planar state with $u_{\mathrm{liquid}}=e^{-2z/l_D}-1+\epsilon a\,e^{ikx+\omega t-q_Lz}$ and $u_{\mathrm{solid}}=\epsilon b\,e^{ikx+\omega t+q_Sz}$, the quasi-stationary equations force $q_L=1/l_D+s$ and $q_S=-1/l_D+s$. The Gibbs–Thomson condition at $z=\zeta$ gives $a=2/l_D-d_0k^2$ and $b=-d_0k^2$, and the Stefan condition gives $\omega=D(q_Sb+q_La-4/l_D^2)$, which simplifies to the displayed formula. Writing $s-1/l_D=k^2/(s+1/l_D)$ shows $\omega>0$ if and only if $d_0l_D(s^2+s/l_D)<1$; since $s$ is strictly increasing in $k$ and the left side equals $2d_0/l_D<1$ at $k=0$, the sign changes exactly once. The spherical case expands the Laplace solution in spherical harmonics and compares the growth rate of each mode with that of the radius. Prerequisites are the well-posedness of the linearized free-boundary problem, the justification of the quasi-stationary approximation, and spherical-harmonic separation for the exterior Laplace problem.

## Sources

- [W. W. Mullins, R. F. Sekerka, Morphological stability of a particle growing by diffusion or heat flow, J. Appl. Phys. 34 (1963) 323–329](https://doi.org/10.1063/1.1702607)
- [W. W. Mullins, R. F. Sekerka, Stability of a planar interface during solidification of a dilute binary alloy, J. Appl. Phys. 35 (1964) 444–451](https://doi.org/10.1063/1.1713333)
