# Magic-Angle Spinning Averaging

Under uniform rotation of a sample about an axis at angle $\theta_R$ to the field, the time average of any secular second-rank interaction is scaled by $P_2(\cos\theta_R)$, so all anisotropies average to zero for every orientation exactly when $\theta_R=\arccos(1/\sqrt3)\approx54.7356^\circ$.

Let $P_2(x)=\tfrac12(3x^2-1)$. Let $\hat z$ be the static field direction, $\hat r$ a unit rotor axis with $\hat r\cdot\hat z=\cos\theta_R$, $\theta_R\in[0,\pi]$, and $R(t)$ rotation about $\hat r$ by angle $\omega_Rt$, $\omega_R\neq0$, period $T_R=2\pi/|\omega_R|$. Let $A$ be a real symmetric traceless $3\times3$ tensor (the anisotropic part of a dipolar or chemical-shift interaction) whose secular frequency is $\omega(t)=\hat z\cdot R(t)AR(t)^{\mathsf T}\hat z$. Then

$$
\frac1{T_R}\int_0^{T_R}\omega(t)\,dt=P_2(\cos\theta_R)\,(\hat r\cdot A\hat r).
$$

In particular, for an axially symmetric interaction $A=\tfrac32\delta(nn^{\mathsf T}-\tfrac13\mathbf 1)$ with unit principal axis $n$, static frequency $\delta P_2(\cos\theta)$, and $\cos\beta=n\cdot\hat r$, the average is $\delta\,P_2(\cos\theta_R)P_2(\cos\beta)$. The average vanishes for all traceless $A$ (equivalently, for all $\beta$) if and only if $P_2(\cos\theta_R)=0$, i.e. $\theta_R=\arccos(1/\sqrt3)$ or $\pi-\arccos(1/\sqrt3)$, where $\arccos(1/\sqrt3)\approx54.7356^\circ$. The isotropic part of the interaction, proportional to $\mathbf 1$, is unchanged by the rotation.

## Context

Magic-angle spinning is the basic technique of high-resolution solid-state NMR, removing the orientation-dependent broadenings that otherwise obscure chemical shifts in powders.

## Depends on

None.

## Proof depends on

None.

## Expansion

Averaging $R(t)AR(t)^{\mathsf T}$ over a period projects $A$ onto tensors invariant under rotations about $\hat r$; the traceless invariant ones are multiples of $\hat r\hat r^{\mathsf T}-\tfrac13\mathbf 1$, and matching $\hat r\cdot(\cdot)\hat r$ fixes the average as $\tfrac32(\hat r\cdot A\hat r)(\hat r\hat r^{\mathsf T}-\tfrac13\mathbf 1)$. Contracting with $\hat z$ gives $(\hat r\cdot A\hat r)P_2(\cos\theta_R)$. Equivalently, the spherical-harmonic addition theorem writes $P_2(\cos\theta(t))$ as $P_2(\cos\theta_R)P_2(\cos\beta)$ plus terms in $\cos(m\omega_Rt+\cdot)$, $m=1,2$, which average to zero. The converse takes $A$ with $\hat r\cdot A\hat r\neq0$. Prerequisites are the invariant theory of $SO(2)\subset SO(3)$ on symmetric tensors and the addition theorem for degree-two harmonics.

## Sources

- E. R. Andrew, A. Bradbury, R. G. Eades, Nuclear Magnetic Resonance Spectra from a Crystal rotated at High Speed, Nature 182, 1659 (1958), [doi:10.1038/1821659a0](https://doi.org/10.1038/1821659a0)
- I. J. Lowe, Free Induction Decays of Rotating Solids, Phys. Rev. Lett. 2, 285-287 (1959), [doi:10.1103/PhysRevLett.2.285](https://doi.org/10.1103/PhysRevLett.2.285)
