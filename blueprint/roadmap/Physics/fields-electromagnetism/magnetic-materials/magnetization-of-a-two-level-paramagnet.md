# Magnetization of a two-level paramagnet and Curie's law

Independent magnetic moments with two orientations in a field $B$, populated by the Boltzmann law at temperature $T$, give the magnetization $N\mu_0\tanh(\mu_0 B/kT)$, which is linear in $B/T$ in weak fields and saturates at $N\mu_0$ in strong ones.

Let $N > 0$ moments per unit volume each have two states: moment component $+\mu_0$ along $B$ with energy $-\mu_0 B$, and $-\mu_0$ with energy $+\mu_0 B$, where $\mu_0 > 0$, $B \in \mathbb R$ is the field component along a fixed axis, $k > 0$ and $T > 0$. With Boltzmann occupation probabilities proportional to $e^{-(\text{energy})/kT}$, the mean moment and the magnetization along the axis are

$$\langle\mu\rangle = \mu_0 \tanh\frac{\mu_0 B}{kT}, \qquad M = N\langle\mu\rangle = N\mu_0\tanh\frac{\mu_0 B}{kT} .$$

$M$ is odd and strictly increasing in $B$, $|M| < N\mu_0$, $M \to \pm N\mu_0$ as $B \to \pm\infty$, and

$$M = \frac{N\mu_0^2}{kT}\, B + O(B^3) \qquad (B \to 0),$$

so the weak-field susceptibility is proportional to $1/T$ (Curie's law). For an electron spin with $g$-factor $g$, $\mu_0 = g\,\mu_B/2$ with $\mu_B = q_e\hbar/(2m)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The two probabilities are $e^{\pm x}/(e^{x} + e^{-x})$ with $x = \mu_0 B/(kT)$, so $\langle\mu\rangle = \mu_0(e^{x} - e^{-x})/(e^{x} + e^{-x})$. The Taylor series of $\tanh$ is odd with linear coefficient $1$. These are the probabilities of a two-state canonical ensemble with energies $\mp\mu_0 B$. For general angular momentum $j$ the weak-field limit becomes $M = N g^2 \frac{j(j+1)}{3}\frac{\mu_B^2 B}{kT}$ (source Eq. (35.24)), and the law at every field strength is given by the Brillouin function.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 35-4, Eqs. (35.8)–(35.25); free online edition, California Institute of Technology, [Chapter 35](https://www.feynmanlectures.caltech.edu/II_35.html).
