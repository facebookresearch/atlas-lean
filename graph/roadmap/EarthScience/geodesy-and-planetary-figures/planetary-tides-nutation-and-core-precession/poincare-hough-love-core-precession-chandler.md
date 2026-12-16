# Poincaré–Hough–Love fluid-core precession, Chandler wobble, and Free Core Nutation theorem

To first order in the ellipticities, a rotating planet with a rigid mantle and an inviscid fluid core has exactly two free rotational modes, the Chandler wobble and the Free Core Nutation, and elastic yielding lengthens the Chandler period by the factor $1/(1-k_2/k_s)$.

Frequencies are angular frequencies in the frame rotating with the planet, positive for prograde motion.

1. (Euler.) A rigid axisymmetric body with principal moments $A=B\lt{C}$ rotating freely about its symmetry axis with angular velocity $\Omega$ has free nutation frequency $\sigma_E=\tfrac{C-A}{A}\Omega$.

2. (Poincaré–Hough.) Let an axisymmetric rigid mantle with equatorial moment $A_m$ contain a homogeneous incompressible inviscid fluid core filling an axisymmetric ellipsoidal cavity, the fluid moving with spatially uniform vorticity, with core moments $A_f\lt{C_f}$ and whole-planet moments $A=A_m+A_f$ and $C$. Let the reference state be uniform rotation $\Omega$ about the symmetry axis with no external torque, and put $e=(C-A)/A$ and $e_f=(C_f-A_f)/A_f$. Then the equations linearized about the reference state have exactly two free normal modes, with frequencies

    $$
    \sigma_{\mathrm{CW}} = \frac{A}{A_m}\,e\,\Omega, \qquad \sigma_{\mathrm{FCN}} = -\Omega\left(1 + \frac{A}{A_m}\,e_f\right),
    $$

    up to terms of second order in $e$ and $e_f$. In a non-rotating frame the second mode, the Free Core Nutation, has the retrograde long-period frequency $-\tfrac{A}{A_m}e_f\Omega$.

3. (Love's elastic correction.) If instead the planet has no fluid core and deforms elastically, with degree-2 tidal Love number $k_2$ and radius $a$, then to first order the Chandler frequency is

    $$
    \sigma_C = \sigma_E\left(1 - \frac{k_2}{k_s}\right), \qquad k_s = \frac{3G(C-A)}{a^5\Omega^2},
    $$

    where $k_s$ is the secular (fluid) Love number.

## Depends on

- [Torque-free rigid body conserved quantities](../../../Physics/classical-mechanics/rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/torque-free-conserved.md)
- [MacCullagh's gravitational quadrupole theorem](../physical-geodesy-and-inverse-gravimetry/maccullagh-gravitational-quadrupole-theorem.md)
- [Clairaut's differential equation and the Radau–Darwin moment-of-inertia theorem](../hydrostatic-planetary-figures-and-rotation/clairaut-ode-and-radau-darwin-inertia.md)
- [Kelvin–Love elastic tidal Love-number theorem and Wu–Peltier viscoelastic normal-mode theorem](kelvin-love-tidal-and-wu-peltier-gia-numbers.md)

## Proof depends on

- [Torque-free rigid body conserved quantities](../../../Physics/classical-mechanics/rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/torque-free-conserved.md)
- [Kelvin–Love elastic tidal Love-number theorem and Wu–Peltier viscoelastic normal-mode theorem](kelvin-love-tidal-and-wu-peltier-gia-numbers.md)

## Sources

- S. S. Hough, The oscillations of a rotating ellipsoidal shell containing fluid, *Philosophical Transactions of the Royal Society of London, Series A* 186 (1895), pp. 469-506, [DOI:10.1098/rsta.1895.0012](https://doi.org/10.1098/rsta.1895.0012), credited through V. Dehant and P. M. Mathews, *Precession, Nutation and Wobble of the Earth*, Cambridge University Press, 2015, chapter "Nutations of a non-rigid Earth", pp. 257-329, [DOI:10.1017/cbo9781316136133.008](https://doi.org/10.1017/cbo9781316136133.008) (not read; unverified).
- H. Poincaré, Sur la précession des corps déformables, *Bulletin Astronomique* 27 (1910), pp. 321-356, [DOI:10.3406/bastr.1910.12831](https://doi.org/10.3406/bastr.1910.12831), credited through V. Dehant and P. M. Mathews, *Precession, Nutation and Wobble of the Earth*, Cambridge University Press, 2015, chapter "Nutations of a non-rigid Earth", pp. 257-329, [DOI:10.1017/cbo9781316136133.008](https://doi.org/10.1017/cbo9781316136133.008) (not read; unverified).
- A. E. H. Love, The yielding of the earth to disturbing forces, *Proceedings of the Royal Society of London, Series A* 82 (1909), pp. 73-88, [DOI:10.1098/rspa.1909.0008](https://doi.org/10.1098/rspa.1909.0008), credited through A. E. H. Love, *Some Problems of Geodynamics*, Cambridge University Press, 1911, Ch. IV, §60, pp. 54-55 (not read; unverified).
