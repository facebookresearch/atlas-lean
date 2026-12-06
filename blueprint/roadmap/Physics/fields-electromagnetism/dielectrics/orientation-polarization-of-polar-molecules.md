# Orientation polarization of polar molecules

Permanent molecular dipoles $p_0$ in thermal equilibrium in a field $E$ align on average as $\langle\cos\theta\rangle = L(p_0 E/kT)$, the Langevin function, giving the weak-field polarization $P = N p_0^2 E/(3kT)$.

Let $N > 0$ molecules per unit volume each carry a dipole of magnitude $p_0 > 0$ with energy $U = -p_0 E\cos\theta$ in a uniform field $E$ along an axis, where $\theta$ is the angle to that axis, and let their directions be distributed on the sphere with density proportional to the Boltzmann factor $e^{-U/kT}$, $T > 0$, where $k > 0$ is Boltzmann's constant. The average $\langle\cos\theta\rangle$, the ratio of integrals below, and the polarization $P = N p_0 \langle\cos\theta\rangle$ along the axis are given by the same formulas for every real $E$, a negative $E$ being the reversed field. With $x = p_0 E/(kT)$, for $E \ge 0$,

$$\langle \cos\theta \rangle = \frac{\int_0^\pi \cos\theta\, e^{x\cos\theta} \sin\theta\, d\theta}{\int_0^\pi e^{x\cos\theta} \sin\theta\, d\theta} = L(x) := \coth x - \frac1x \quad (x > 0), \qquad L(0) = 0,$$

and $P = N p_0 L(x)$. The function $L$ extends to an odd real-analytic function on $\mathbb R$ with $0 \le L(x) < 1$ for $x \ge 0$, $L(x) \to 1$ as $x \to \infty$, and $L(x) = x/3 + O(x^3)$ as $x \to 0$. Hence

$$P = \frac{N p_0^2}{3kT}\, E + O(E^3) \ \text{as } E \to 0 \text{ from either side}, \qquad \kappa - 1 = \frac{N p_0^2}{3\epsilon_0 kT} \ \text{to first order in } E,$$

the last form for a dilute gas, where the local field is the applied field and $\epsilon_0 > 0$ is the vacuum permittivity.

## Remarks

**The source's claim, not stated by the linked declaration.** The same computation with $\mu$ and $B$ gives the classical paramagnetic magnetization $M = N\mu^2 B/(3kT)$ in weak fields. (Feynman, Leighton and Sands, Volume II, Section 35-4, Eq. (35.9).) The source writes: "Proceeding exactly as we did in Section 11-3, we find that for small magnetic fields $\mathbf M$ is directed parallel to $\mathbf B$ and has the magnitude $M=\frac{N\mu^2B}{3kT}$." and "This approximate formula is correct only for $\mu B/kT$ much less than one."

## Expansion

Derived here, not stated in the source: substitute $u = \cos\theta$, as the source does for the linearized integrand (Section 11-3, between Eqs. (11.19) and (11.20)): the denominator is $2\sinh x/x$ and the ratio is $\frac{d}{dx}\log(2\sinh x/x) = \coth x - 1/x$. Expand $\coth x = 1/x + x/3 - x^3/45 + \dots$.

Derived here, not stated in the source: for $E \lt 0$, the substitution $\theta \mapsto \pi - \theta$ turns the two integrals for $E$ into those for $-E$, the numerator changing sign, so $\langle\cos\theta\rangle$ and $P$ are odd in $E$, as $L$ is. Hence $\langle\cos\theta\rangle = L(x)$ and $P = N p_0 L(x)$ for every real $E$, and $L(x) = x/3 + O(x^3)$ as $x \to 0$ gives $P = N p_0^2 E/(3kT) + O(E^3)$ as $E \to 0$ from either side.

The source linearizes the Boltzmann factor before averaging, Eq. (11.17), which yields the weak-field formula directly. Derived here, not stated in the source: the closed form $L$ is the exact average under the same model.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 11-3, Eqs. (11.14)–(11.21); free online edition, California Institute of Technology, [Chapter 11](https://www.feynmanlectures.caltech.edu/II_11.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 35-4, Eq. (35.9) (the classical magnetic analogue); free online edition, California Institute of Technology, [Chapter 35](https://www.feynmanlectures.caltech.edu/II_35.html).
