# Rossby–Ertel conservation with Boussinesq buoyancy

In a rotating Boussinesq fluid, the buoyancy gradient entering potential vorticity includes the background stratification.

The Coriolis parameter in Cartesian coordinates $(x,y,z)$ is $f=f_0+\beta y$ with $f_0,\beta\in\mathbb R$; $\mathbf e_z$ is the upward unit vector. On an open region in $\mathbb R^3$ and an open time interval, let velocity $\mathbf u$, kinematic pressure perturbation $p$ and buoyancy perturbation $b$ be $C^2$. Write $w=\mathbf u\cdot\mathbf e_z$ and let $B(z)$ be a $C^2$ reference buoyancy with $N^2(z)=B'(z)>0$. Set $D_t=\partial_t+\mathbf u\cdot\nabla$.

Suppose the motion is inviscid and adiabatic, with no external forcing, and satisfies the nonhydrostatic Boussinesq equations

$$
D_t\mathbf u+f\mathbf e_z\times\mathbf u=-\nabla p+b\mathbf e_z,
\qquad \nabla\cdot\mathbf u=0,
\qquad D_t b+N^2w=0.
$$

Then the Rossby–Ertel scalar in buoyancy units obeys

$$
q=(\nabla\times\mathbf u+f\mathbf e_z)\cdot\nabla(B+b),
\qquad D_t q=0.
$$

Here $b\mathbf e_z$ enters the momentum balance explicitly. Compare the [compressible Ertel theorem](ertel-potential-vorticity-conservation.md), which assumes a conservative body force.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. L. Wagner and W. R. Young, [*Available potential vorticity and wave-averaged quasi-geostrophic flow*](https://www-pord.ucsd.edu/wryoung/reprintPDFs/APV1.pdf), J. Fluid Mech. 785 (2015), §2, pp. 403–404, (2.1)–(2.9) and the line following (2.9). Here $q$ denotes their $\Pi$, not their available potential vorticity.
- P. H. Haynes, [*Fluid Dynamics of Climate (PHH part)*](https://www.damtp.cam.ac.uk/user/phh1/atmosocean/notes2020-21_lectures11-15_19-24.pdf), Cambridge Part III, 27 November 2020, §8.1, p. 2, (8.2)–(8.3), and §9.3, pp. 7–8, first formula for $P$. The buoyancy convention multiplies that density-based $P$ by $-g$, with $g$ the magnitude of gravity.
