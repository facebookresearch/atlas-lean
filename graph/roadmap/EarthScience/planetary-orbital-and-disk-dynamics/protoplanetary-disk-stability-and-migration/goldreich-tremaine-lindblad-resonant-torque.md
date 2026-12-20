# Goldreich–Tremaine Lindblad resonant torque theorem

An external rotating potential exerts on a thin disk at each Lindblad resonance a torque given by a closed formula that is independent of the dissipation mechanism.

Let a thin disk have surface density $\Sigma(r)$, angular velocity $\Omega(r)$ and epicyclic frequency $\kappa(r)$, and let it be perturbed by a potential rotating rigidly with pattern speed $\Omega_p$, such as that of a planet on a circular orbit, decomposed as

$$
\Phi_p(r,\varphi,t)=\sum_{m\ge1}\Phi_m(r)\cos[m(\varphi-\Omega_pt)].
$$

Let $D(r)=\kappa^2-m^2(\Omega-\Omega_p)^2$. A Lindblad resonance of order $m$ is a radius $r_L$ with $D(r_L)=0$ and $D'(r_L)\ne0$: inner if $m(\Omega-\Omega_p)=\kappa$ and outer if $m(\Omega-\Omega_p)=-\kappa$. To linear order in $\Phi_p$, the torque exerted on the disk by the $m$th component at $r_L$ is

$$
T_m=-\frac{m\pi^2\Sigma}{r\,dD/dr}\left[r\frac{d\Phi_m}{dr}+\frac{2\Omega}{\Omega-\Omega_p}\Phi_m\right]^2\Bigg|_{r=r_L}.
$$

This value is the same in the limit of weak dissipation whether the angular momentum is absorbed locally or carried away by density waves launched at the resonance. For a Keplerian disk, $T_m>0$ at outer and $T_m<0$ at inner Lindblad resonances with $m\ge2$, so the perturber loses angular momentum to the disk outside its orbit and gains it from the disk inside.

## Depends on

- [Vis-viva equation](../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/vis-viva.md)

## Proof depends on

None.

## Sources

- P. Goldreich and S. Tremaine, The excitation of density waves at the Lindblad and corotation resonances by an external potential, *The Astrophysical Journal* 233 (1979), no. 3, pp. 857-871, [DOI:10.1086/157448](https://doi.org/10.1086/157448), credited for the Lindblad-resonance torque formula and its signs at inner and outer resonances, as presented in P. J. Armitage, *Astrophysics of Planet Formation*, 2nd edition, Cambridge University Press (2020), Sections 7.1.2 (Physics of Gas Disk Torques) and 7.1.3 (Torque Formulae), pp. 251-257, [DOI:10.1017/9781108344227](https://doi.org/10.1017/9781108344227) (not read; unverified).
