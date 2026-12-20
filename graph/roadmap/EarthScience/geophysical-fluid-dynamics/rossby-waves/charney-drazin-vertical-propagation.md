# Charney–Drazin criterion for vertical propagation

Consider stationary disturbances of a zonal current $U(z)$ in the linear Boussinesq
quasi-geostrophic model. Let $x,y$ point east and north, and let height $z$ range over
an open interval $I$ above the lower boundary. Take constant buoyancy frequency $N>0$,
reference Coriolis parameter $f_0\ne0$ and meridional Coriolis gradient $\beta>0$.
Assume $U\in C^2(I;\mathbb R)$ is nowhere zero on $I$ and the northward gradient of the
basic potential vorticity is positive there:

$$
Q_y(z)=\beta-\frac{f_0^2}{N^2}U''(z)>0.
$$

Let $k\ne0$ and $\ell$ be real horizontal wavenumbers. For a streamfunction perturbation
$\psi(x,y,z)=\operatorname{Re}\big(F(z)e^{i(kx+\ell y)}\big)$ with $F\in C^2(I;\mathbb C)$,
the stationary interior equation

$$
U\partial_x\!\left(\partial_x^2\psi+\partial_y^2\psi+
  \frac{f_0^2}{N^2}\partial_z^2\psi\right)+Q_y\partial_x\psi=0
$$

holds for all $(x,y,z)\in\mathbb R^2\times I$ if and only if the vertical amplitude satisfies

$$
F''+M(z)F=0,\qquad
M(z)=\frac{N^2}{f_0^2}\left(\frac{Q_y(z)}{U(z)}-k^2-\ell^2\right).
$$

The **local vertical propagation criterion** at each $z\in I$ is

$$
M(z)>0 \quad\Longleftrightarrow\quad 0<U(z)<\frac{Q_y(z)}{k^2+\ell^2}.
$$

Here propagation means a real, nonzero local vertical wavenumber with square $M(z)$.
For varying $U$ this is a local test, not a claim of transmission across the whole interval.

## Depends on

- [Continuous quasi-geostrophic potential vorticity](../potential-vorticity-and-baroclinic-instability/quasi-geostrophic-potential-vorticity-equation.md): the interior equation.
- [Buoyancy frequency of a linear density profile](../buoyancy-frequency-of-a-stratified-ocean/brunt-vaisala-from-gradient.md)

## Proof depends on

- [The complex exponential is its own derivative](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Chain rule for functions of one variable](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Derivative of a product](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)

## Sources

- [P. H. Haynes, *Fluid Dynamics of Climate (PHH part)*, University of Cambridge, 27 November 2020 (§10.1, p. 13, (10.1); §10.3, pp. 15–16, the stationary vertical equation, local wavenumber and critical wind speed)][haynes2020climate].

[haynes2020climate]: https://www.damtp.cam.ac.uk/user/phh1/atmosocean/notes2020-21_lectures11-15_19-24.pdf#page=15
