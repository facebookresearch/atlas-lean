# Plasma frequency and the dispersion of transverse waves in a free-electron gas

In a cold collisionless gas of free electrons on a neutralizing background, displaced electrons oscillate at the plasma frequency $\omega_p = \sqrt{N q_e^2/(\epsilon_0 m)}$, and transverse waves propagate only above it, with $c^2 k^2 = \omega^2 - \omega_p^2$.

Let $N > 0$ be the electron density, $q_e > 0$ the elementary charge, so that each electron carries the charge $-q_e$, $m > 0$ the electron mass, $\epsilon_0, c > 0$, and $\omega_p^2 = N q_e^2/(\epsilon_0 m)$. Model the gas in the linear approximation: the electron velocity field $v$ obeys $m\,\partial_t v = -q_e E$ (the magnetic force and the density change are second order), the current is $j = -N q_e v$, and $E, B, j$ satisfy Maxwell's equations with $c^2\nabla\times B = j/\epsilon_0 + \partial_t E$.

1. (Longitudinal oscillation.) A uniform slab displacement $s(t)$ of the electrons along $x$ produces the restoring field $E_x = N q_e s/\epsilon_0$ and, with the force $-q_e E_x$ on each electron, the equation $m\ddot s = -(N q_e^2/\epsilon_0)\, s$, so $s$ oscillates at angular frequency $\omega_p$.

2. (Transverse waves.) For $\omega > 0$, $k \in \mathbb C$ and $E_0 \ne 0$ with $E_0 \perp e_z$, the field $E = \operatorname{Re}\big(E_0 e^{i(\omega t - k z)}\big)$, with the corresponding $B$ and $v$, solves the model if and only if

    $$c^2 k^2 = \omega^2 - \omega_p^2, \qquad \text{equivalently} \qquad n^2 := \frac{c^2 k^2}{\omega^2} = 1 - \frac{\omega_p^2}{\omega^2} .$$

    So $k$ is real for $\omega \ge \omega_p$. For $0 < \omega < \omega_p$, $k = \pm i\kappa$ with $\kappa = \sqrt{\omega_p^2 - \omega^2}/c$; neither sign gives a field bounded on all of space, and on the half-space $z > 0$, as for a wave entering a gas that fills $z > 0$, the bounded choice $k = -i\kappa$ decays in amplitude as $e^{-\kappa z}$. For $\omega > \omega_p$ on either real propagating branch ($k\ne0$), the phase speed $|\omega/k|$ exceeds $c$, while the group speed $|d\omega/dk|=c^2|k|/\omega$ is less than $c$. Both signed velocities point along $+z$ for $k>0$ and along $-z$ for $k<0$; the speed comparison excludes the cutoff $k=0$.

## Depends on

None.

## Proof depends on

None.

## Expansion

For part 1, Gauss's law $\partial_x E_x = \rho/\epsilon_0$ with the uncovered charge density $\rho = N q_e\, \partial_x s$ (electrons of charge $-q_e$ moved by $s$) gives the field, the constant of integration vanishing for fields that are zero outside the disturbed region. For part 2, take the curl of Faraday's law: transverse plane waves have $\nabla\cdot E = 0$, so $c^2 k^2 E = \omega^2 E - (N q_e^2/(\epsilon_0 m)) E$, using $\partial_t j = -N q_e\,\partial_t v = N q_e^2 E/m$. The source's general free-electron index $n^2 = 1 + \frac{N q_e^2}{m\epsilon_0}\frac{1}{-\omega^2 + i\gamma\omega}$ reduces to this at zero damping $\gamma = 0$; its low-frequency limit gives the skin depth.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 7-3, Eqs. (7.16)–(7.25); free online edition, California Institute of Technology, [Chapter 7](https://www.feynmanlectures.caltech.edu/II_07.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 32-6, Eq. (32.38), and Section 32-7, Eqs. (32.50)–(32.51); free online edition, California Institute of Technology, [Chapter 32](https://www.feynmanlectures.caltech.edu/II_32.html).
