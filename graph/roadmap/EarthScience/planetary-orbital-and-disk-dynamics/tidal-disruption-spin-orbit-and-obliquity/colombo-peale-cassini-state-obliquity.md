# Colombo–Peale Cassini-state obliquity equilibrium theorem

When a body's orbit precesses uniformly, its spin axis has two or four equilibrium orientations, all coplanar with the orbit normal and the precession axis.

Let $\mathbf{s}$ be the unit spin axis of a rotating body and $\mathbf{n}$ its unit orbit normal, which precesses uniformly at rate $g\ne0$ about a fixed unit vector $\mathbf{k}$ at constant inclination $I\in(0,\pi/2)$. Let $\alpha>0$ be the spin-axis precession constant; for an axisymmetric body with moments $A<C$ spinning at rate $\omega$ in an orbit of mean motion $n$, $\alpha=\frac{3n^2}{2\omega}\frac{C-A}{C}$. The orbit-averaged gyroscopic equation is

$$
\frac{d\mathbf{s}}{dt}=\alpha(\mathbf{s}\cdot\mathbf{n})(\mathbf{s}\times\mathbf{n}),
$$

and in the frame rotating with the orbital node it is Hamiltonian on the unit sphere with

$$
\mathcal{H}(\mathbf{s})=-\frac{\alpha}{2}(\mathbf{s}\cdot\mathbf{n})^2-g\,(\mathbf{s}\cdot\mathbf{k}).
$$

The equilibria in this frame, the Cassini states, satisfy:

1. $\mathbf{s}$, $\mathbf{n}$ and $\mathbf{k}$ are coplanar.

2. With signed angles measured in that plane from $\mathbf{n}$, so that $\mathbf{k}$ lies at angle $I$ and $\mathbf{s}$ at obliquity $\theta$,

    $$
    \alpha\sin\theta\cos\theta+g\sin(\theta-I)=0.
    $$

3. This equation has exactly four solutions $\theta\in(-\pi,\pi]$ if

    $$
    \left|\frac{g}{\alpha}\right|^{2/3}\left(\sin^{2/3}I+\cos^{2/3}I\right)<1,
    $$

    and exactly two if the reverse strict inequality holds. With four states, three are extrema of $\mathcal{H}$ and hence Lyapunov stable, and one is a saddle and unstable; with two states, both are extrema and stable.

Thus a body in a Cassini state keeps a constant obliquity while its spin axis precesses with the orbit normal, generalizing Cassini's laws for the Moon.

## Depends on

- [Brouwer–Kozai J2 nodal regression and critical-inclination theorem](brouwer-kozai-j2-critical-inclination.md)

## Proof depends on

None.

## Sources

- G. Colombo, Cassini's second and third laws, *The Astronomical Journal* 71 (1966), pp. 891-896, [DOI:10.1086/109983](https://doi.org/10.1086/109983), as presented in S. Tremaine, *Dynamics of Planetary Systems*, Princeton Series in Astrophysics, Princeton University Press (2023), Section 7.4 (Colombo's top and Cassini states), pp. 379-388 (not read; unverified).
- S. J. Peale, Generalized Cassini's laws, *The Astronomical Journal* 74 (1969), pp. 483-489, [DOI:10.1086/110825](https://doi.org/10.1086/110825), as presented in S. Tremaine, *Dynamics of Planetary Systems*, Princeton Series in Astrophysics, Princeton University Press (2023), Section 7.4 (Colombo's top and Cassini states), pp. 379-388 (not read; unverified).
