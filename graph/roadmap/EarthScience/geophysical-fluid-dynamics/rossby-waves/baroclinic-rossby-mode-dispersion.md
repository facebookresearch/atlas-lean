# Dispersion of a baroclinic Rossby mode

In the linear quasi-geostrophic model about rest on a $\beta$-plane, fix a baroclinic
vertical mode $P$ with finite equivalent depth $h>0$ as in the
[equivalent-depth reduction](equivalent-depth-reduction.md). Let $g>0$ be gravitational
acceleration and $f(y)=f_0+\beta y$ the Coriolis parameter at northward coordinate $y$,
with $f_0\ne0$ and $\beta>0$. Write $L_D^2=gh/f_0^2$ for the squared deformation radius.

Let $k,\ell$ be real zonal and meridional wavenumbers with $k^2+\ell^2>0$.
For real amplitude $A\ne0$ and angular frequency $\omega\in\mathbb R$, the streamfunction

$$
\psi(x,y,z,t)=P(z)\,A\cos(kx+\ell y-\omega t)
$$

solves the linearized potential-vorticity equation at every horizontal position $(x,y)$,
interior height $z$ and time $t$ if and only if

$$
\omega=-\frac{\beta k}{k^2+\ell^2+L_D^{-2}}.
$$

## Depends on

- [Vertical eigenproblem for the equivalent depth](equivalent-depth-reduction.md)
- [Continuous quasi-geostrophic potential vorticity](../potential-vorticity-and-baroclinic-instability/quasi-geostrophic-potential-vorticity-equation.md)
- [Rotating shallow water on a β-plane](../rotating-shallow-water-waves/f-plane-and-beta-plane-shallow-water-equations.md): the Coriolis parameter and deformation radius.

## Proof depends on

- [Reduction to the single-layer horizontal equation](equivalent-depth-reduction.md)
- [Vorticity residual of a plane Rossby mode](rossby-mode-beta-plane-residual.md)
- [Chain rule for functions of one variable](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)

## Sources

- [P. H. Haynes, *Large-scale Atmosphere-Ocean Dynamics*, University of Cambridge, 10 January 2004 (§4.3, p. 23, (4.4); §5.1, p. 31, (5.1)–(5.2), plane waves about rest; §5.2, p. 33, (5.7)–(5.10), the equation and radius for each vertical mode)][haynes2004atmosocean].

[haynes2004atmosocean]: https://www.damtp.cam.ac.uk/user/phh1/atmosocean/atmos-ocean.pdf#page=31
