# Deep-water gravity-wave dispersion limit

In the deep-water limit $H \to +\infty$, the finite-depth surface gravity-wave dispersion relation $\omega^2 = g|k|\tanh(|k|H)$ converges monotonically to $\omega(k) = \sqrt{g|k|}$, with group velocity equal to half the phase velocity.

**Lemma.** Let $g > 0$ be gravitational acceleration, let $d \in \{1, 2\}$, and let $k \in \mathbb{R}^d \setminus \{0\}$ with Euclidean wavenumber $|k| > 0$. For every depth $H > 0$, let $\omega_H(k) = \sqrt{g |k| \tanh(|k| H)} > 0$ be the positive branch of the finite-depth linearized surface gravity-wave dispersion relation. Then:

1. For every $H > 0$, $\omega_H(k) < \sqrt{g|k|}$, and $H \mapsto \omega_H(k)$ is strictly increasing on $(0, \infty)$ with limit

$$
\lim_{H \to +\infty} \omega_H(k) = \omega(k) := \sqrt{g |k|}.
$$

2. On $\mathbb{R}^d \setminus \{0\}$, the deep-water gravity-wave dispersion relation $\omega(k) = \sqrt{g|k|}$ is smooth and positively homogeneous of degree $1/2$, with phase speed and group velocity

$$
c_p(k) = \frac{\omega(k)}{|k|} = \sqrt{\frac{g}{|k|}}, \qquad \mathbf{v}_g(k) = \nabla_k \omega(k) = \frac{1}{2}\sqrt{\frac{g}{|k|}}\,\frac{k}{|k|} = \frac{1}{2} c_p(k) \frac{k}{|k|}.
$$

In particular, $|\mathbf{v}_g(k)| = \frac{1}{2} c_p(k)$ for all $k \ne 0$, and the radial second derivative $\frac{d^2 \omega}{d|k|^2} = -\frac{1}{4} g^{1/2} |k|^{-3/2}$ is strictly negative.

## Depends on

- [Dispersion relation from the linearized free-surface conditions](../../../EarthScience/geophysical-fluid-dynamics/dispersion-of-surface-gravity-waves/dispersion-from-surface-conditions.md)
- [Surface gravity waves have positive squared frequency](../../../EarthScience/geophysical-fluid-dynamics/dispersion-of-surface-gravity-waves/dispersion-positive.md)
- [Group velocity of a narrow-band wave packet](../superposition-beats-and-group-velocity/group-velocity-of-a-wave-packet.md)

## Proof depends on

- [Dispersion relation from the linearized free-surface conditions](../../../EarthScience/geophysical-fluid-dynamics/dispersion-of-surface-gravity-waves/dispersion-from-surface-conditions.md)
- [Surface gravity waves have positive squared frequency](../../../EarthScience/geophysical-fluid-dynamics/dispersion-of-surface-gravity-waves/dispersion-positive.md)
- [Group velocity of a narrow-band wave packet](../superposition-beats-and-group-velocity/group-velocity-of-a-wave-packet.md)

## Sources

- G. B. Whitham, *Linear and Nonlinear Waves*, Wiley-Interscience (1974; repr. 1999), Chapter 13, Section 13.1, pp. 434–438, [DOI:10.1002/9781118032954](https://doi.org/10.1002/9781118032954).
- O. M. Phillips, *On the dynamics of unsteady gravity waves of finite amplitude. Part 1. The elementary interactions*, J. Fluid Mech. 9(2) (1960), 193–217, Section 2, [DOI:10.1017/s0022112060001043](https://doi.org/10.1017/s0022112060001043).
