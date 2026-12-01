# Orientation polarization of polar molecules

Permanent molecular dipoles $p_0$ in thermal equilibrium in a field $E$ align on average as $\langle\cos\theta\rangle = L(p_0 E/kT)$, the Langevin function, giving the weak-field polarization $P = N p_0^2 E/(3kT)$.

Let $N > 0$ molecules per unit volume each carry a dipole of magnitude $p_0 > 0$ with energy $U = -p_0 E\cos\theta$ in a uniform field $E \ge 0$, where $\theta$ is the angle to the field, and let their directions be distributed on the sphere with density proportional to the Boltzmann factor $e^{-U/kT}$, $T > 0$. With $x = p_0 E/(kT)$,

$$\langle \cos\theta \rangle = \frac{\int_0^\pi \cos\theta\, e^{x\cos\theta} \sin\theta\, d\theta}{\int_0^\pi e^{x\cos\theta} \sin\theta\, d\theta} = L(x) := \coth x - \frac1x \quad (x > 0), \qquad L(0) = 0,$$

and the polarization along the field is $P = N p_0 L(x)$. The function $L$ extends to an odd real-analytic function on $\mathbb R$ with $0 \le L(x) < 1$ for $x \ge 0$, $L(x) \to 1$ as $x \to \infty$, and $L(x) = x/3 + O(x^3)$. Hence

$$P = \frac{N p_0^2}{3kT}\, E + O(E^3), \qquad \kappa - 1 = \frac{N p_0^2}{3\epsilon_0 kT} \ \text{to first order in } E,$$

the last form for a dilute gas, where the local field is the applied field. The same computation with $\mu$ and $B$ gives the classical paramagnetic magnetization $M = N\mu^2 B/(3kT)$ in weak fields.

## Depends on

None.

## Proof depends on

None.

## Expansion

Substitute $u = \cos\theta$: the denominator is $2\sinh x/x$ and the ratio is $\frac{d}{dx}\log(2\sinh x/x) = \coth x - 1/x$. Expand $\coth x = 1/x + x/3 - x^3/45 + \dots$. The source linearizes the Boltzmann factor before averaging, Eq. (11.17), which yields the weak-field formula directly; the closed form $L$ is the exact average under the same model.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 11-3, Eqs. (11.14)–(11.21); free online edition, California Institute of Technology, [Chapter 11](https://www.feynmanlectures.caltech.edu/II_11.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 35-4, Eq. (35.9) (the classical magnetic analogue); free online edition, California Institute of Technology, [Chapter 35](https://www.feynmanlectures.caltech.edu/II_35.html).
