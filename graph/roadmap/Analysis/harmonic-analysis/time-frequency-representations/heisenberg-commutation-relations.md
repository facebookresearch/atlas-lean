# Heisenberg commutation relations and Fourier intertwining

For $d \ge 1$, translation and modulation operators on $L^2(\mathbb{R}^d)$ commute only up to a unimodular phase factor determined by the canonical bilinear pairing, making $(x, \omega) \mapsto \pi(x, \omega)$ a projective unitary representation intertwined by the Fourier transform.

Let $x, x_1, x_2, \omega, \omega_1, \omega_2 \in \mathbb{R}^d$ and $f \in L^2(\mathbb{R}^d)$. Under the Fourier transform $\mathcal{F} f(\xi) = \int_{\mathbb{R}^d} f(t) e^{-2\pi i \langle t, \xi \rangle}\,dt$ extended unitarily to $L^2(\mathbb{R}^d)$, the following operator identities hold on $L^2(\mathbb{R}^d)$ (and pointwise on $\mathcal{S}(\mathbb{R}^d)$):

$$
T_x M_\omega = e^{-2\pi i \langle x, \omega \rangle} M_\omega T_x,
$$

$$
\pi(x_1, \omega_1)\,\pi(x_2, \omega_2) = e^{-2\pi i \langle x_1, \omega_2 \rangle} \pi(x_1 + x_2, \omega_1 + \omega_2),
$$

$$
\pi(x, \omega)^* = e^{-2\pi i \langle x, \omega \rangle} \pi(-x, -\omega).
$$

Moreover, the Fourier transform intertwines translations and modulations via

$$
\mathcal{F} T_x = M_{-x} \mathcal{F}, \qquad \mathcal{F} M_\omega = T_\omega \mathcal{F}, \qquad \mathcal{F} \pi(x, \omega) = e^{2\pi i \langle x, \omega \rangle} \pi(\omega, -x) \mathcal{F}.
$$

Consequently, two time-frequency shifts $\pi(x_1, \omega_1)$ and $\pi(x_2, \omega_2)$ commute if and only if the symplectic form $\langle x_2, \omega_1 \rangle - \langle x_1, \omega_2 \rangle$ belongs to $\mathbb{Z}$.

## Depends on

- [Translation, modulation, and time-frequency shift operators](time-frequency-shift-operators.md)
- [Plancherel inner-product identity on $L^2$](plancherel-inner-product-identity.md)

## Proof depends on

- [Translation, modulation, and time-frequency shift operators](time-frequency-shift-operators.md)
- [Plancherel inner-product identity on $L^2$](plancherel-inner-product-identity.md)
- [Time-shift rule for the Fourier transform](../../control-theory/transfer-functions-and-feedback/signals-and-linear-systems/fourier-shift.md)
- [Modulation rule for the Fourier transform](../../control-theory/transfer-functions-and-feedback/signals-and-linear-systems/fourier-modulation.md)

## Sources

- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 1, §1.2, Lemma 1.2.1, and Chapter 9, §9.1, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
- G. B. Folland, *Harmonic Analysis in Phase Space*, Annals of Mathematics Studies 122, Princeton University Press, 1989, Chapter 1, §1.2, [doi:10.1515/9781400882427](https://doi.org/10.1515/9781400882427).
