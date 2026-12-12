# Gaussian-window STFT of time-frequency shifted Gaussians

For the standard Gaussian $g(t) = e^{-\pi \|t\|^2}$ on $\mathbb{R}^d$, the Short-Time Fourier Transform of any time-frequency shifted Gaussian $M_\eta T_u g$ is an explicit phase-modulated Gaussian centered at $(u, \eta)$ in phase space, attaining equality in Lieb's STFT uncertainty principle.

Let $d \ge 1$, let $g(t) = e^{-\pi \|t\|^2}$ (with $\|g\|_{L^2(\mathbb{R}^d)} = 2^{-d/4}$), and let $\phi(t) = 2^{d/4} g(t)$ be the $L^2$-normalized Gaussian. Then for all $(u, \eta), (x, \omega) \in \mathbb{R}^d \times \mathbb{R}^d$,

$$
V_g\bigl(M_\eta T_u g\bigr)(x, \omega) = 2^{-d/2}\,e^{-\pi i \langle x + u, \omega - \eta \rangle}\,e^{-\frac{\pi}{2}(\|x - u\|^2 + \|\omega - \eta\|^2)},
$$

and for the unit-normalized window $\phi$,

$$
V_\phi\bigl(M_\eta T_u \phi\bigr)(x, \omega) = e^{-\pi i \langle x + u, \omega - \eta \rangle}\,e^{-\frac{\pi}{2}(\|x - u\|^2 + \|\omega - \eta\|^2)}.
$$

In particular, its modulus $|V_\phi(M_\eta T_u \phi)(x, \omega)| = e^{-\frac{\pi}{2}(\|x - u\|^2 + \|\omega - \eta\|^2)}$ matches the Gaussian coherent-state overlap in the Segal–Bargmann–Fock space and satisfies $\iint_{\mathbb{R}^{2d}} |V_\phi \phi(x, \omega)|^p\,dx\,d\omega = (2/p)^d$ for every $p \ge 1$. Moreover, the Gaussian ambiguity function is strictly positive everywhere:

$$
A(g, g)(x, \omega) = 2^{-d/2}\,e^{-\frac{\pi}{2}(\|x\|^2 + \|\omega\|^2)} > 0.
$$

## Depends on

- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)
- [Fourier transform of a Gaussian on a real inner product space](../time-frequency-representations/gaussian-fourier-transform.md)
- [Bargmann transform and Gaussian Short-Time Fourier Transform](../time-frequency-representations/bargmann-transform-and-gaussian-stft.md)

## Proof depends on

- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)
- [Time-frequency covariance of the Short-Time Fourier Transform](../time-frequency-representations/stft-covariance-property.md)
- [Fourier transform of a Gaussian on a real inner product space](../time-frequency-representations/gaussian-fourier-transform.md)
- [Ambiguity function and symplectic Fourier duality](../time-frequency-representations/ambiguity-function-and-symplectic-fourier-transform.md)

## Sources

- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 1, §1.5, Lemma 1.5.2, and Chapter 3, §3.4, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
- G. B. Folland, *Harmonic Analysis in Phase Space*, Annals of Mathematics Studies 122, Princeton University Press, 1989, Chapter 1, §1.6, [doi:10.1515/9781400882427](https://doi.org/10.1515/9781400882427).
