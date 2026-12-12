# Translation, modulation, and time-frequency shift operators

For $d \ge 1$ and phase-space coordinates $(x, \omega) \in \mathbb{R}^d \times \mathbb{R}^d$, the translation operator $T_x$, the modulation operator $M_\omega$, and the composite time-frequency shift $\pi(x, \omega) = M_\omega T_x$ act as unitary operators on $L^2(\mathbb{R}^d)$ and continuous automorphisms of $\mathcal{S}(\mathbb{R}^d)$.

For a complex-valued measurable function $f \colon \mathbb{R}^d \to \mathbb{C}$ and $x, \omega, t \in \mathbb{R}^d$, define

$$
(T_x f)(t) = f(t - x), \qquad (M_\omega f)(t) = e^{2\pi i \langle \omega, t \rangle} f(t),
$$

and the time-frequency shift operator $\pi(z) = \pi(x, \omega)$ for $z = (x, \omega) \in \mathbb{R}^{2d}$ by

$$
\pi(x, \omega) f(t) = (M_\omega T_x f)(t) = e^{2\pi i \langle \omega, t \rangle} f(t - x).
$$

Each $T_x$, $M_\omega$, and $\pi(x, \omega)$ preserves $L^p(\mathbb{R}^d)$ norms for all $1 \le p \le \infty$, acts as a unitary operator on $L^2(\mathbb{R}^d)$ (with adjoints $T_x^* = T_{-x}$, $M_\omega^* = M_{-\omega}$, and $\pi(x, \omega)^* = T_{-x} M_{-\omega}$), and maps the Schwartz space $\mathcal{S}(\mathbb{R}^d)$ continuously onto itself. For fixed $f \in L^p(\mathbb{R}^d)$ with $1 \le p < \infty$, the map $(x, \omega) \mapsto \pi(x, \omega) f$ is strongly continuous from $\mathbb{R}^{2d}$ into $L^p(\mathbb{R}^d)$.

Throughout this development, the $L^2(\mathbb{R}^d)$ inner product is linear in the first argument and conjugate-linear in the second: $\langle f, g \rangle = \int_{\mathbb{R}^d} f(t)\overline{g(t)}\,dt$.

## Depends on

- [Fourier transform on the Schwartz space](../fourier-transform/fourier-transform-clm.md)
- [Cauchy–Schwarz inequality](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Proof depends on

- [Fourier transform on the Schwartz space](../fourier-transform/fourier-transform-clm.md)
- [Cauchy–Schwarz inequality](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 1, §1.2 (Equations (1.13)–(1.16)) and Chapter 3, §3.1, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
- G. B. Folland, *Harmonic Analysis in Phase Space*, Annals of Mathematics Studies 122, Princeton University Press, 1989, Chapter 1, §1.2, [doi:10.1515/9781400882427](https://doi.org/10.1515/9781400882427).
