# Mow biphasic creep and stress-relaxation theorem for cartilage

In linear biphasic theory, confined compression creep of cartilage reduces to a diffusion equation; the surface displacement under a step load has an explicit series solution with time constant $h^2/(H_Ak)$ and equilibrium strain $\sigma_0/H_A$.

Let a homogeneous layer of thickness $h>0$ of a biphasic material, an intrinsically incompressible linear elastic solid with aggregate modulus $H_A>0$ saturated by an intrinsically incompressible inviscid fluid with constant permeability $k>0$, rest on an impermeable rigid base in a confining chamber. At $t=0$ a constant compressive stress $\sigma_0>0$ is applied through a free-draining porous platen. Let $\delta(t)$ be the surface displacement.

**Theorem (Mow, Kuei, Lai and Armstrong, 1980).** Under the hypotheses above the solid displacement satisfies $u_t=H_Ak\,u_{zz}$, and

$$
\delta(t)=\frac{\sigma_0h}{H_A}\Bigl[1-\sum_{n=0}^{\infty}\frac{8}{(2n+1)^2\pi^2}\exp\Bigl(-\frac{(2n+1)^2\pi^2H_Akt}{4h^2}\Bigr)\Bigr],\qquad t\ge0 ,
$$

so $\delta(0)=0$, $\delta$ increases strictly to $\sigma_0h/H_A$, and the slowest relaxation time is $4h^2/(\pi^2H_Ak)$.

## Depends on

None.

## Proof depends on

- [Darcy's law with intrinsic permeability and hydraulic head](../../../../Physics/fluid-mechanics/flow-in-porous-media/darcy-law-with-intrinsic-permeability-and-hydraulic-head.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Linear biphasic mixture equations with intrinsically incompressible constituents and diffusive drag
2. Reduction of confined compression to a diffusion equation for the solid displacement
3. Series solution for creep under step load, its time constant and equilibrium strain

## Sources

- [V. C. Mow, S. C. Kuei, W. M. Lai and C. G. Armstrong, *Biphasic creep and stress relaxation of articular cartilage in compression: theory and experiments*, J. Biomech. Eng. 102 (1980), 73-84](https://doi.org/10.1115/1.3138202)
