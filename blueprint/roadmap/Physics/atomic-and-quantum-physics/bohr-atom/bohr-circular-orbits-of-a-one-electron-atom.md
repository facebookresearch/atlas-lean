# Bohr's circular orbits of a one-electron atom

For an electron on a circular Coulomb orbit about a fixed nucleus, Bohr's condition that the angular momentum be $n\hbar$ fixes the radius $n^2\hbar^2/(mk)$, the speed $k/(n\hbar)$ and the energy $-mk^2/(2\hbar^2 n^2)$, and is equivalent to his binding-energy rule $W = n h f / 2$.

Let $m > 0$, $\hbar > 0$, $h = 2\pi\hbar$ and $k > 0$; for a nucleus of charge $Ze$ and an electron of charge $-e$, $k = Ze^2 / (4\pi\varepsilon_0)$. The nucleus is fixed at the origin and the electron moves nonrelativistically on a circle of radius $r > 0$ with speed $v > 0$ under the attraction $k/r^2$, so that $m v^2 / r = k / r^2$. Its orbital frequency is $f = v / (2\pi r)$, its angular momentum $L = m v r$, its kinetic energy $T = \tfrac12 m v^2$, its potential energy $V = -k/r$, and its binding energy $W = -(T + V)$.

1. Every circular orbit has $V = -2T$ and $W = T > 0$.
2. For $n \in \{1, 2, 3, \dots\}$ the condition $L = n\hbar$ holds for exactly one circular orbit, with

    $$r_n = \frac{n^2 \hbar^2}{m k}, \qquad v_n = \frac{k}{n\hbar}, \qquad f_n = \frac{m k^2}{2\pi \hbar^3 n^3}, \qquad T_n + V_n = -\frac{R}{n^2}, \quad R = \frac{m k^2}{2\hbar^2} .$$

3. For a circular orbit, $L = n\hbar$ if and only if $W = \tfrac12\, n h f$.
4. In SI units $r_n = n^2 a_0 / Z$ and $v_n = Z\alpha c / n$, with $a_0 = 4\pi\varepsilon_0 \hbar^2 / (m e^2)$ and $\alpha = e^2 / (4\pi\varepsilon_0 \hbar c)$; the energies $-R/n^2$ are the three-dimensional Bohr levels of the [hydrogen-like atom](../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/energy-level-eq-hydrogen-energy.md) with principal quantum number $n$.

Bohr's 1913 paper first stated the rule of part 3, binding energy equal to $n$ times half a quantum $h f$, and noted that for circular orbits it is the condition of part 2. The orbits are a model: the nucleus is taken infinitely heavy, the motion classical between transitions, and radiation is not emitted on a stationary orbit. Transition frequencies between these levels are Rydberg's formula, and the [correspondence limit](correspondence-limit-of-bohr-transition-frequencies.md) compares them with $f_n$.

## Expansion

Part 1: $m v^2 = k/r$ gives $T = k/(2r) = -V/2$. Part 2: from $m v^2 r = k$ and $m v r = n\hbar$, $v = k/(n\hbar)$ and $r = n\hbar / (m v)$. Part 3: $W = T$ and $T / f = \pi m v r = \pi L$, so $W = \tfrac12 n h f$ exactly when $L = n h / (2\pi)$. Part 4 substitutes $k$.

Statement prerequisites:

- [Three-dimensional Bohr levels are the hydrogen-like levels with Z = 1](../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/energy-level-eq-hydrogen-energy.md): the levels part 4 identifies

Proof prerequisites:

- [Three-dimensional Bohr levels are the hydrogen-like levels with Z = 1](../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/energy-level-eq-hydrogen-energy.md): the identification in part 4

## Sources

- N. Bohr, "On the constitution of atoms and molecules", *Philosophical Magazine*, Series 6, 26 (1913), 1–25, Part I, Section 1 (“General considerations”: orbit relations, p. 3; binding-energy rule $W = \tau h\omega / 2$ and stationary states, Eqs. (2)–(3), p. 5), and Section 3 (the angular-momentum form, p. 15). [doi:10.1080/14786441308634955](https://doi.org/10.1080/14786441308634955)
