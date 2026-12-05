# Debye acoustic-continuum phonon model and cutoff frequency

The three-dimensional Debye model approximates all $3N$ acoustic lattice modes of a solid of volume $V$ by linear dispersion $\omega = c_s |\mathbf{k}|$ truncated at a Debye cutoff $\omega_D = c_s(6\pi^2 N/V)^{1/3}$, giving density of states $g_D(\omega) = \frac{3V\omega^2}{2\pi^2 c_s^3}$ on $[0, \omega_D]$.

Let $N \ge 1$ be the number of atoms in a three-dimensional crystal of volume $V > 0$, let $\hbar, k_B > 0$, and let $c_s > 0$ be the effective isotropic acoustic sound speed (defined for one longitudinal speed $c_L > 0$ and two transverse speeds $c_T > 0$ by the polarization average $3 c_s^{-3} = c_L^{-3} + 2 c_T^{-3}$).

**1. Debye cutoff wavevector and frequency.** Replacing the first Brillouin zone by a sphere of radius $k_D > 0$ containing exactly $N$ wavevectors ($\frac{V}{(2\pi)^3}\frac{4\pi}{3}k_D^3 = N$) and taking linear acoustic dispersion $\omega(\mathbf{k}) = c_s |\mathbf{k}|$ for all three polarizations yields the **Debye wavevector**, **Debye cutoff frequency**, and **Debye temperature**:

$$
k_D = \left(\frac{6\pi^2 N}{V}\right)^{1/3}, \qquad \omega_D = c_s k_D = c_s\left(\frac{6\pi^2 N}{V}\right)^{1/3}, \qquad \Theta_D = \frac{\hbar\omega_D}{k_B}.
$$

**2. Debye phonon density of states.** The total vibrational density of states is

$$
g_D(\omega) = \begin{cases} \dfrac{3V\omega^2}{2\pi^2 c_s^3} = \dfrac{9N\omega^2}{\omega_D^3} & \text{if } 0 \le \omega \le \omega_D, \\ 0 & \text{otherwise}, \end{cases}
$$

which preserves the exact total number of vibrational degrees of freedom: $\int_0^{\omega_D} g_D(\omega)\,d\omega = 3N$.

**3. Vibrational internal energy.** Populating each harmonic mode with the Bose–Einstein thermal mean energy $\hbar\omega\big((e^{\hbar\omega/(k_B T)} - 1)^{-1} + \frac{1}{2}\big)$ for $T > 0$ gives the Debye internal energy

$$
U_D(T) = U_{\mathrm{zp}} + \int_0^{\omega_D} \frac{\hbar\omega\,g_D(\omega)}{e^{\hbar\omega/(k_B T)} - 1}\,d\omega, \qquad U_{\mathrm{zp}} = \frac{9}{8}N k_B \Theta_D.
$$

## Context

Standard undergraduate-to-graduate continuum model of lattice vibrations, improving on the single-frequency Einstein oscillator model by retaining low-frequency acoustic phonons with $\omega \propto |\mathbf{k}|$.

## Depends on

- [Acoustic and optical phonon dispersion of a one-dimensional harmonic diatomic chain](diatomic-chain-phonon-dispersion.md)
- [Einstein Heat Capacity](../../../Chemistry/chemical-thermodynamics/quantum-statistics-and-fluctuations/einstein-heat-capacity.md)

## Proof depends on

None.

## Expansion

Check $\int_0^{\omega_D} (9N\omega^2/\omega_D^3)\,d\omega = 3N$ and compute the zero-point energy directly:

$$
U_{\mathrm{zp}} = \int_0^{\omega_D} \frac{1}{2}\hbar\omega\,\frac{9N\omega^2}{\omega_D^3}\,d\omega = \frac{9}{8}N\hbar\omega_D = \frac{9}{8}N k_B \Theta_D.
$$

## Sources

- P. Debye, "Zur Theorie der spezifischen Wärmen", *Annalen der Physik* 344 (39), 789–839 (1912), [doi.org](https://doi.org/10.1002/andp.19123441404).
- N. W. Ashcroft and N. D. Mermin, *Solid State Physics* (Holt, Rinehart and Winston, 1976), Chapter 23, Eqs. (23.21)–(23.27), pp. 458–460.
- C. Kittel, *Introduction to Solid State Physics*, 8th ed. (Wiley, 2005), Chapter 5, pp. 113–117.
