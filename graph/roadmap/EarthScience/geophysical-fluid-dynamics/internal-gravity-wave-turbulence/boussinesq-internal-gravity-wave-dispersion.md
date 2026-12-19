# Internal gravity-wave dispersion relation and orthogonal group velocity

Linearizing the non-rotating inviscid incompressible Boussinesq equations with constant buoyancy frequency $N > 0$ yields the degree-zero homogeneous dispersion relation $\omega(k) = N|k_h|/|k|$ ($k_h \ne 0$), whose group velocity is orthogonal to the wavevector.

**Theorem.** Let $N > 0$ be a constant Brunt–Väisälä buoyancy frequency and $f \in [0, N)$ a constant Coriolis frequency. Linearizing the three-dimensional inviscid incompressible Boussinesq equations about a resting stably stratified state for a plane wave $\exp(\mathrm{i}(k \cdot x - \omega t))$ with wavevector $k = (k_h, k_z) \in \mathbb{R}^2 \times \mathbb{R}$, $k \ne 0$, gives:

1. **Rotating inertia–gravity dispersion:** Nontrivial plane-wave modes with $\omega > 0$ satisfy

    $$
    \omega^2(k) = \frac{N^2 |k_h|^2 + f^2 k_z^2}{|k|^2}, \qquad |k|^2 = |k_h|^2 + k_z^2,
    $$

    constraining all propagating wave frequencies to the interval $[f, N]$.

2. **Non-rotating internal gravity waves ($f = 0$):** For $k_h \ne 0$, the positive frequency branch is

    $$
    \omega(k) = N \frac{|k_h|}{|k|} = N \sin\vartheta,
    $$

    where $\vartheta \in (0, \pi/2]$ is the acute angle between $k$ and the vertical line (so $\sin\vartheta = |k_h|/|k|$). This dispersion relation is positively homogeneous of degree $0$: $\omega(\lambda k) = \omega(k)$ for all $\lambda > 0$.

3. **Orthogonality of group and phase velocities ($f = 0$):** For $f = 0$ and $k_h \ne 0$, the group velocity $\mathbf{v}_g(k) = \nabla_k \omega(k)$ satisfies

    $$
    \mathbf{v}_g(k) = \frac{N}{|k|^3 |k_h|} \left( k_z^2 k_h, \; -|k_h|^2 k_z \right), \qquad k \cdot \mathbf{v}_g(k) = 0.
    $$

    When $k_z = 0$ one has $\mathbf{v}_g(k) = 0$ (no energy propagation); whenever $k_z \ne 0$, $\mathbf{v}_g(k) \ne 0$ and energy propagates along the wave crests (perpendicular to the wavevector) with vertical group velocity opposite in sign to the vertical phase velocity.

## Depends on

- [Buoyancy frequency of a linear profile and its stability signs](../buoyancy-frequency-of-a-stratified-ocean/brunt-vaisala-from-gradient.md)
- [A displaced Boussinesq parcel obeys the buoyancy oscillator equation](../buoyancy-frequency-of-a-stratified-ocean/boussinesq-parcel-oscillator.md)
- [Group velocity of a narrow-band wave packet](../../../Physics/waves-and-acoustics/superposition-beats-and-group-velocity/group-velocity-of-a-wave-packet.md)

## Proof depends on

- [Buoyancy frequency of a linear profile and its stability signs](../buoyancy-frequency-of-a-stratified-ocean/brunt-vaisala-from-gradient.md)
- [A displaced Boussinesq parcel obeys the buoyancy oscillator equation](../buoyancy-frequency-of-a-stratified-ocean/boussinesq-parcel-oscillator.md)
- [Group velocity of a narrow-band wave packet](../../../Physics/waves-and-acoustics/superposition-beats-and-group-velocity/group-velocity-of-a-wave-packet.md)

## Sources

- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Chapter 7, Sections 7.3 and 7.6, pp. 259, 276, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
- P. Müller, G. Holloway, F. Henyey, and N. Pomphrey, *Nonlinear interactions among internal gravity waves*, Rev. Geophys. 24(3) (1986), 493–536, Section 2, [DOI:10.1029/rg024i003p00493](https://doi.org/10.1029/rg024i003p00493).
