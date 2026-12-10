# Bargmann transform and Gaussian Short-Time Fourier Transform

For $d \ge 1$, the Bargmann transform maps $f \in L^2(\mathbb{R}^d)$ to an entire function $\mathcal{B} f$ on $\mathbb{C}^d$ whose weighted modulus coincides with the Gaussian-window Short-Time Fourier Transform of $f$.

For $f \in L^2(\mathbb{R}^d)$ and $z = x + i\omega \in \mathbb{C}^d$ ($x, \omega \in \mathbb{R}^d$), define the Bargmann transform by

$$
(\mathcal{B} f)(z) = 2^{d/4} \int_{\mathbb{R}^d} f(t)\,e^{2\pi t \cdot z - \pi t \cdot t - \frac{\pi}{2} z \cdot z}\,dt,
$$

where $u \cdot v = \sum_{j=1}^d u_j v_j$ is the bilinear dot product on $\mathbb{C}^d$. For each $z \in \mathbb{C}^d$, the kernel $t \mapsto e^{2\pi t \cdot z - \pi t \cdot t - \frac{\pi}{2} z \cdot z}$ belongs to $\mathcal{S}(\mathbb{R}^d) \subset L^2(\mathbb{R}^d)$, so the integral converges absolutely and defines an entire function $\mathcal{B} f$ on $\mathbb{C}^d$.

Let $\phi(t) = 2^{d/4} e^{-\pi \|t\|^2}$ be the $L^2$-normalized Gaussian window ($\|\phi\|_{L^2(\mathbb{R}^d)} = 1$). Completing the square in the exponent yields the exact identity linking the Bargmann transform to the Gaussian STFT:

$$
V_\phi f(x, -\omega) = e^{\pi i \langle x, \omega \rangle}\,e^{-\frac{\pi}{2}(|x|^2 + |\omega|^2)}\,(\mathcal{B} f)(x + i\omega)
$$

for all $x, \omega \in \mathbb{R}^d$. In particular, $|V_\phi f(x, -\omega)| = e^{-\frac{\pi}{2}|z|^2} |(\mathcal{B} f)(z)|$ with $z = x + i\omega$, reducing Gaussian Gabor sampling and phase retrieval to entire-function problems in $\mathcal{F}^2(\mathbb{C}^d)$.

## Depends on

- [Short-Time Fourier Transform](short-time-fourier-transform.md)
- [Segal–Bargmann–Fock space](segal-bargmann-fock-space.md)
- [The Gaussian is a Schwartz function](../../distributions/schwartz-space/gaussian-mem-schwartz.md)
- [Fourier transform of a Gaussian on a real inner product space](gaussian-fourier-transform.md)

## Proof depends on

- [Short-Time Fourier Transform](short-time-fourier-transform.md)
- [Segal–Bargmann–Fock space](segal-bargmann-fock-space.md)
- [Fourier transform of a Gaussian on a real inner product space](gaussian-fourier-transform.md)

## Sources

- V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform, Part I*, Comm. Pure Appl. Math. 14 (1961), 187–214, §2, [doi:10.1002/cpa.3160140303](https://doi.org/10.1002/cpa.3160140303).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 3, §3.4, Equations (3.24)–(3.25) and Proposition 3.4.1, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
- G. B. Folland, *Harmonic Analysis in Phase Space*, Annals of Mathematics Studies 122, Princeton University Press, 1989, Chapter 1, §1.6, [doi:10.1515/9781400882427](https://doi.org/10.1515/9781400882427).
