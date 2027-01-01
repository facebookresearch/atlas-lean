# Equivalent-depth reduction for a vertical Rossby mode

Let $x,y$ point east and north, $t$ denote time and $z\in[0,H]$ measure height above a flat
bed. Take $H>0$, gravitational acceleration $g>0$, a reference Coriolis parameter $f_0\ne0$
and a constant meridional Coriolis gradient $\beta\in\mathbb R$. Let the buoyancy frequency
$N\in C^1([0,H];\mathbb R)$ be strictly positive.

Fix a rigid-lid mode of finite equivalent depth $h>0$: a real profile
$P\in C^2([0,H])$, not identically zero, satisfying

$$
\frac{d}{dz}\!\left(\frac{P'}{N^2}\right)=-\frac{P}{gh}\quad (0<z<H),
\qquad P'(0)=P'(H)=0.
$$

For any real $C^3$ horizontal amplitude $\phi(x,y,t)$ on $\mathbb R^3$, set
$\psi(x,y,z,t)=P(z)\phi(x,y,t)$ and $\Delta_{xy}=\partial_x^2+\partial_y^2$.
The streamfunction $\psi$ satisfies the three-dimensional quasi-geostrophic equation
linearized about rest throughout $0<z<H$,

$$
\partial_t\!\left(\Delta_{xy}\psi+
  \partial_z\!\left(\frac{f_0^2}{N^2}\partial_z\psi\right)\right)
  +\beta\partial_x\psi=0,
$$

if and only if $\phi$ satisfies the single-layer quasi-geostrophic equation of depth $h$
for all $x,y,t$:

$$
\partial_t\!\left(\Delta_{xy}\phi-\frac{\phi}{L_D^2}\right)
  +\beta\partial_x\phi=0,\qquad L_D^2=\frac{gh}{f_0^2}.
$$

Here $L_D>0$ is the deformation radius of the mode.

## Depends on

- [Rigid-lid vertical modes of Rossby waves](rigid-lid-vertical-modes.md): the constant-$N$ case of the vertical problem.
- [Continuous quasi-geostrophic potential vorticity](../potential-vorticity-and-baroclinic-instability/quasi-geostrophic-potential-vorticity-equation.md)
- [Single-layer potential vorticity](../quasigeostrophic-energy-and-enstrophy/potential-vorticity.md)
- [Rotating shallow water and the deformation radius](../rotating-shallow-water-waves/f-plane-and-beta-plane-shallow-water-equations.md)

## Proof depends on

- [Derivative of a product](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)

## Sources

- [P. H. Haynes, *Fluid Dynamics of Climate (PHH part)*, University of Cambridge, 27 November 2020 (§10.2, pp. 13–14, (10.3) and the horizontal equation and deformation radius below it; §15.2, p. 38, (15.13) and the definition of equivalent depth)][haynes2020climate].
- [P. H. Haynes, *Large-scale Atmosphere-Ocean Dynamics*, University of Cambridge, 10 January 2004 (§5.2, p. 33, (5.7)–(5.10))][haynes2004atmosocean].

[haynes2020climate]: https://www.damtp.cam.ac.uk/user/phh1/atmosocean/notes2020-21_lectures11-15_19-24.pdf#page=14
[haynes2004atmosocean]: https://www.damtp.cam.ac.uk/user/phh1/atmosocean/atmos-ocean.pdf#page=33
