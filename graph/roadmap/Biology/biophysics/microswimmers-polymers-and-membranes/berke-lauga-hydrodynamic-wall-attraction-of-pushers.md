# Berke-Turner-Berg-Lauga hydrodynamic wall attraction of pushers

Modelling a swimming cell as a force dipole near a no-slip wall, its image flow makes pushers drift toward the wall when parallel and rotate toward the parallel orientation, with rates that scale as $h^{-2}$ and $h^{-3}$.

Let a swimmer be a point force dipole of strength $p$ ($p>0$ for pushers, $p<0$ for pullers) at height $h>0$ above an infinite plane no-slip wall in an incompressible Newtonian fluid of viscosity $\mu>0$ at zero Reynolds number, with swimming axis at angle $\theta\in[-\pi/2,\pi/2]$ to the wall, and let the cell be an axisymmetric body of aspect ratio $r\ge1$ with Bretherton shape factor $\Gamma=(r^2-1)/(r^2+1)$, responding to the image flow at leading far-field order.

**Theorem (Berke, Turner, Berg and Lauga, 2008).** Under the hypotheses above the wall-normal drift and the rotation rate are

$$
u_z=-\frac{3p}{64\pi\mu h^2}\bigl(1-3\sin^2\theta\bigr),\qquad \dot\theta=-\frac{3p\cos\theta\sin\theta}{64\pi\mu h^3}\Bigl(1+\frac\Gamma2\bigl(1+\sin^2\theta\bigr)\Bigr).
$$

The drift does not depend on $\Gamma$. For pushers the orientation $\theta=0$ is stable for every $\Gamma\in[0,1)$, and in it the swimmer is attracted to the wall.

## Depends on

None.

## Proof depends on

- [Blake's image system for a Stokeslet near a no-slip wall](blake-image-system-for-a-stokeslet-near-a-wall.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Force-dipole model of a swimming cell and its image system near a no-slip wall
2. Wall-normal drift of the dipole, which depends only on its strength, height and orientation
3. Rotation rate including the Bretherton shape factor of an elongated body, and stability of the wall-parallel orientation for pushers

## Sources

- [A. P. Berke, L. Turner, H. C. Berg and E. Lauga, *Hydrodynamic attraction of swimming microorganisms by surfaces*, Phys. Rev. Lett. 101 (2008), 038102](https://doi.org/10.1103/PhysRevLett.101.038102)
