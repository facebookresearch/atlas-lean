# Kelvin–Love elastic tidal Love-number theorem and Wu–Peltier viscoelastic normal-mode theorem

The linear response of a spherically symmetric planet to a degree-$n$ tidal potential is described by Love numbers, given in closed form for Kelvin's homogeneous incompressible sphere and, for Maxwell viscoelastic planets, by a finite sum of exponentially relaxing normal modes.

1. (Love numbers.) Let a non-rotating, self-gravitating, spherically symmetric, isotropic, linearly elastic planet of radius $a$ and surface gravity $g$, in hydrostatic prestress, be perturbed by an external potential of degree $n\ge2$,

    $$
    W(r,\theta,\phi) = \left(\frac{r}{a}\right)^nW_nY_n(\theta,\phi),
    $$

    with $Y_n$ a spherical harmonic of degree $n$. The static response has the same angular dependence, and there are numbers $h_n,k_n,l_n$, independent of the order of $Y_n$ and of the amplitude $W_n$, such that on $r=a$ the radial displacement is $h_nW_nY_n/g$, the horizontal displacement is $l_nW_n\nabla_1Y_n/g$, with $\nabla_1$ the surface gradient on the unit sphere, and the potential of the deformation is $k_nW_nY_n$.

2. (Kelvin's sphere.) For a homogeneous incompressible planet of density $\rho$ and rigidity $\mu\gt0$, with $g=\tfrac{4}{3}\pi{G}\rho{a}$ and $\tilde\mu=19\mu/(2\rho{g}a)$,

    $$
    h_2 = \frac{5/2}{1+\tilde\mu}, \qquad k_2 = \frac{3/2}{1+\tilde\mu} = \frac{3}{5}h_2,
    $$

    with fluid limits $h_2\to5/2$ and $k_2\to3/2$ as $\mu\to0$.

3. (Viscoelastic normal modes.) If each layer is a Maxwell material with rigidity $\mu$ and viscosity $\nu\gt0$, the Laplace-transformed response to an impulsive potential follows from the elastic one by replacing $\mu$ by

    $$
    \mu(s) = \frac{\mu s}{s + \mu/\nu}.
    $$

    For finitely many homogeneous incompressible layers $k_n(s)$ is a rational function of $s$ with elastic limit $k_n^E=\lim_{s\to\infty}k_n(s)$ and fluid limit $k_n^f=k_n(0)$. If its poles $-s_1,\dots,-s_J$ are simple and real with $s_j\gt0$, then

    $$
    k_n(s) = k_n^E + \sum_{j=1}^J\frac{r_j}{s+s_j}, \qquad k_n(t) = k_n^E\delta(t) + \sum_{j=1}^Jr_je^{-s_jt}H(t), \qquad k_n^f = k_n^E + \sum_{j=1}^J\frac{r_j}{s_j},
    $$

    with $H$ the Heaviside function, and similarly for $h_n$, $l_n$ and the load Love numbers. For Kelvin's sphere with Maxwell rheology there is exactly one mode:

    $$
    k_2(s) = \frac{3}{2}\,\frac{s+\mu/\nu}{(1+\tilde\mu)s+\mu/\nu}, \qquad s_1 = \frac{\mu}{\nu(1+\tilde\mu)}, \qquad r_1 = \frac{3}{2}\,\frac{\tilde\mu}{1+\tilde\mu}\,s_1.
    $$

## Depends on

- [Shell theorem](../../../Physics/classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/shell-theorem.md)
- [MacCullagh's gravitational quadrupole theorem](../physical-geodesy-and-inverse-gravimetry/maccullagh-gravitational-quadrupole-theorem.md)
- [The Adams–Williamson density gradient](../../solid-earth-geophysics/adams-williamson-equation/density-gradient-adams-williamson.md)

## Proof depends on

- [Shell theorem](../../../Physics/classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/shell-theorem.md)

## Sources

- W. Thomson (Lord Kelvin), On the rigidity of the earth, *Philosophical Transactions of the Royal Society of London* 153 (1863), pp. 573-582, [DOI:10.1098/rstl.1863.0027](https://doi.org/10.1098/rstl.1863.0027), credited through A. E. H. Love, *Some Problems of Geodynamics*, Cambridge University Press, 1911, Ch. IV, §54, from p. 49 (not read; unverified).
- A. E. H. Love, The yielding of the earth to disturbing forces, *Proceedings of the Royal Society of London, Series A* 82 (1909), pp. 73-88, [DOI:10.1098/rspa.1909.0008](https://doi.org/10.1098/rspa.1909.0008), credited through A. E. H. Love, *Some Problems of Geodynamics*, Cambridge University Press, 1911, Ch. IV, §59, eqs. (2) to (4), pp. 52-53 (not read; unverified).
- V. Dehant and P. M. Mathews, *Precession, Nutation and Wobble of the Earth*, Cambridge University Press, 2015, chapter "Deformable Earth – Love numbers", pp. 210-256, [DOI:10.1017/cbo9781316136133.007](https://doi.org/10.1017/cbo9781316136133.007) (not read; unverified).
- W. R. Peltier, *The impulse response of a Maxwell Earth*, Reviews of Geophysics 12(4) (1974), pp. 649-669, [DOI:10.1029/RG012i004p00649](https://doi.org/10.1029/RG012i004p00649), Section 3 (viscoelastic normal-mode relaxation expansion, item 3) (not read; unverified).
