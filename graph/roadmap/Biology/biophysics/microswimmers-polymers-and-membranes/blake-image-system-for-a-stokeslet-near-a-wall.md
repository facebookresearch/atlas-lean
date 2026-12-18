# Blake's image system for a Stokeslet near a no-slip wall

The Stokes flow of a point force at height $h$ above a no-slip plane wall is given exactly by adding, at the mirror point, an opposite Stokeslet, a Stokes doublet of strength proportional to $h$ and a source dipole of strength proportional to $h^2$.

Let $\mu>0$, $h>0$ and let a point force $\mathbf{F}$ act at $\mathbf{x}_0=(0,0,h)$ in an incompressible Newtonian fluid occupying $z>0$, governed by the Stokes equations with no slip on $z=0$ and velocity decaying at infinity. Write $\mathbf{r}=\mathbf{x}-\mathbf{x}_0$, $\mathbf{R}=\mathbf{x}-\mathbf{x}_0^*$ with $\mathbf{x}_0^*=(0,0,-h)$, and $G_{ij}(\mathbf{r})=\delta_{ij}/|\mathbf{r}|+r_ir_j/|\mathbf{r}|^3$. Greek indices range over the wall-parallel directions $1,2$ and repeated indices are summed.

**Theorem (Blake, 1971).** Under the hypotheses above the velocity at every $\mathbf{x}$ with $z>0$, $\mathbf{x}\ne\mathbf{x}_0$, is

$$
u_i=\frac{F_j}{8\pi\mu}\Bigl[G_{ij}(\mathbf{r})-G_{ij}(\mathbf{R})+2h\bigl(\delta_{j\alpha}\delta_{\alpha k}-\delta_{j3}\delta_{3k}\bigr)\frac{\partial}{\partial R_k}\Bigl(\frac{hR_i}{|\mathbf{R}|^3}-\frac{\delta_{i3}}{|\mathbf{R}|}-\frac{R_iR_3}{|\mathbf{R}|^3}\Bigr)\Bigr],
$$

and it vanishes on $z=0$. Far from the force, the flow decays like $|\mathbf{x}|^{-2}$ for a wall-parallel force and like $|\mathbf{x}|^{-3}$ for a wall-normal force.

## Depends on

None.

## Proof depends on

- [Stokes flow past a sphere](../../../Physics/fluid-mechanics/stokes-settling-velocity/stokes-flow-past-a-sphere.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Stokeslet fundamental solution and the no-slip condition on a plane wall
2. Construction of the image Stokeslet, Stokes doublet and source dipole at the mirror point
3. Verification of no-slip and the far-field decay rates for wall-parallel and wall-normal forcing

## Sources

- [J. R. Blake, *A note on the image system for a stokeslet in a no-slip boundary*, Proc. Cambridge Philos. Soc. 70 (1971), 303-310](https://doi.org/10.1017/S0305004100049902)
