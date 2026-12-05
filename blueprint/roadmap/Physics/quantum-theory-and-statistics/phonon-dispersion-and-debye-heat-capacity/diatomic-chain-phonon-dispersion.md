# Acoustic and optical phonon dispersion of a one-dimensional harmonic diatomic chain

A one-dimensional harmonic chain of alternating masses $M_1 \ge M_2 > 0$ coupled by spring constant $K > 0$ with cell spacing $a > 0$ has an acoustic and an optical phonon branch, sound speed $v_s = a\sqrt{K/(2(M_1+M_2))}$, and a frequency gap $(\sqrt{2K/M_1}, \sqrt{2K/M_2})$ whenever $M_1 > M_2$.

**Theorem.** Let $M_1 \ge M_2 > 0$, $K > 0$, and primitive cell length $a > 0$. Consider the harmonic equations of motion for longitudinal displacements $u_n(t)$ (mass $M_1$) and $v_n(t)$ (mass $M_2$) in unit cell $n \in \mathbb{Z}$ with nearest-neighbor spring constant $K$:

$$
M_1 \ddot u_n = K(v_n + v_{n-1} - 2u_n), \qquad M_2 \ddot v_n = K(u_{n+1} + u_n - 2v_n).
$$

Substituting the Bloch travelling-wave ansatz $(u_n(t), v_n(t)) = (U, V)e^{i(kna - \omega t)}$ with wavevector $k \in [-\pi/a, \pi/a]$ gives a $2\times 2$ Hermitian generalized eigenvalue problem whose nonnegative eigenfrequencies $\omega_-(k) \le \omega_+(k)$ satisfy

$$
\omega_\pm^2(k) = K\left(\frac{1}{M_1} + \frac{1}{M_2}\right) \pm K\sqrt{\left(\frac{1}{M_1} + \frac{1}{M_2}\right)^2 - \frac{4\sin^2(ka/2)}{M_1 M_2}}.
$$

**1. Acoustic branch ($\omega_-$).** At $k = 0$, $\omega_-(0) = 0$ with in-phase motion $U = V$, and as $k \to 0$ the dispersion is linear with exact long-wavelength sound speed

$$
\lim_{k \to 0} \frac{\omega_-(k)}{|k|} = v_s := a\sqrt{\frac{K}{2(M_1 + M_2)}}.
$$

At the zone boundaries $k = \pm\pi/a$, $\omega_-(\pm\pi/a) = \sqrt{2K/M_1}$.

**2. Optical branch ($\omega_+$) and phonon band gap.** At $k = 0$, $\omega_+(0) = \sqrt{2K(1/M_1 + 1/M_2)}$ with out-of-phase motion $M_1 U + M_2 V = 0$; at $k = \pm\pi/a$, $\omega_+(\pm\pi/a) = \sqrt{2K/M_2}$. Whenever $M_1 > M_2$, the open interval

$$
\left(\sqrt{\frac{2K}{M_1}},\ \sqrt{\frac{2K}{M_2}}\right)
$$

is a forbidden frequency gap containing no real-wavevector normal mode; when $M_1 = M_2 = M$, the gap closes and the two branches fold the monatomic dispersion $2\sqrt{K/M}|\sin(ka/4)|$ onto $[-\pi/a, \pi/a]$.

## Context

Undergraduate solid-state lattice-dynamics counterpart to electronic band splitting: introducing a two-atom basis splits the single monatomic vibrational branch into an acoustic branch and a gapped optical branch.

## Depends on

- [Normal-mode frequencies of a monatomic chain](../../elasticity-and-structures/vibrations-of-a-monatomic-chain/chain-normal-mode-angular-frequency.md)
- [First Brillouin zone](../../../Geometry/discrete-geometry/part-02/reciprocal-lattices-and-brillouin-zones/first-brillouin-zone.md)

## Proof depends on

- [Normal-mode frequencies of a monatomic chain](../../elasticity-and-structures/vibrations-of-a-monatomic-chain/chain-normal-mode-angular-frequency.md)

## Expansion

Substituting the Bloch ansatz yields the secular determinant $(2K - M_1\omega^2)(2K - M_2\omega^2) - K^2|1 + e^{-ika}|^2 = 0$. Using $|1 + e^{-ika}|^2 = 4 - 4\sin^2(ka/2)$ gives $M_1 M_2 \omega^4 - 2K(M_1+M_2)\omega^2 + 4K^2\sin^2(ka/2) = 0$, whose quadratic roots are $\omega_\pm^2(k)$. With $S = 1/M_1 + 1/M_2$, rationalizing

$$
\omega_-^2(k) = \frac{4K\sin^2(ka/2)}{M_1 M_2\Big(S + \sqrt{S^2 - 4\sin^2(ka/2)/(M_1 M_2)}\Big)}
$$

directly gives $\omega_-(k)/|k| \to a\sqrt{K/(2(M_1+M_2))}$, and $\sin^2(\pi/2) = 1$ gives $\omega_-(\pm\pi/a)^2 = 2K/M_1$ and $\omega_+(\pm\pi/a)^2 = 2K/M_2$.

## Sources

- M. Born and K. Huang, *Dynamical Theory of Crystal Lattices* (Oxford University Press, 1954), Chapter II, Section 5, [Oxford Academic](https://academic.oup.com/book/53028).
- N. W. Ashcroft and N. D. Mermin, *Solid State Physics* (Holt, Rinehart and Winston, 1976), Chapter 22, Eqs. (22.34)–(22.42), pp. 433–437.
- C. Kittel, *Introduction to Solid State Physics*, 8th ed. (Wiley, 2005), Chapter 4, Eqs. (19)–(24), pp. 96–99.
