# Cross-Wigner distribution

For $f, g \in L^2(\mathbb{R}^d)$, the cross-Wigner distribution $W(f, g)$ is a sesquilinear quadratic phase-space representation obtained by centering the signal correlation symmetrically around time $x$; it equals a rescaled, phase-adjusted Short-Time Fourier Transform with reflected window.

For $f, g \in L^2(\mathbb{R}^d)$ and $(x, \omega) \in \mathbb{R}^d \times \mathbb{R}^d$, define the cross-Wigner distribution by

$$
W(f, g)(x, \omega) = \int_{\mathbb{R}^d} f\!\left(x + \frac{t}{2}\right)\overline{g\!\left(x - \frac{t}{2}\right)}\,e^{-2\pi i \langle t, \omega \rangle}\,dt,
$$

and the Wigner distribution of $f$ by $W f = W(f, f)$. Letting $(\mathcal{I} g)(t) = g(-t)$ denote spatial reflection, substituting $u = x + t/2$ gives the exact relation to the Short-Time Fourier Transform:

$$
W(f, g)(x, \omega) = 2^d\,e^{4\pi i \langle x, \omega \rangle}\,V_{\mathcal{I} g} f(2x, 2\omega).
$$

Consequently, $W(f, g) \in C_0(\mathbb{R}^{2d}) \cap L^2(\mathbb{R}^{2d})$ with $|W(f, g)(x, \omega)| \le 2^d \|f\|_2 \|g\|_2$. Moreover, $W(g, f) = \overline{W(f, g)}$, so $W f$ is real-valued everywhere, and $W$ is strictly phase-space covariant without an external phase factor:

$$
W\bigl(\pi(u, \eta) f, \pi(u, \eta) g\bigr)(x, \omega) = W(f, g)(x - u, \omega - \eta)
$$

for all $(u, \eta), (x, \omega) \in \mathbb{R}^{2d}$.

## Depends on

- [Short-Time Fourier Transform](short-time-fourier-transform.md)
- [Translation, modulation, and time-frequency shift operators](time-frequency-shift-operators.md)

## Proof depends on

- [Short-Time Fourier Transform](short-time-fourier-transform.md)
- [Time-frequency covariance of the Short-Time Fourier Transform](stft-covariance-property.md)

## Sources

- E. Wigner, *On the quantum correction for thermodynamic equilibrium*, Phys. Rev. 40 (1932), 749–759, [doi:10.1103/PhysRev.40.749](https://doi.org/10.1103/PhysRev.40.749).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 4, §4.3, Lemma 4.3.1 and Proposition 4.3.2, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
- G. B. Folland, *Harmonic Analysis in Phase Space*, Annals of Mathematics Studies 122, Princeton University Press, 1989, Chapter 1, §1.8, [doi:10.1515/9781400882427](https://doi.org/10.1515/9781400882427).
