# Bessel-function spectrum of frequency-modulation synthesis

Frequency-modulation synthesis produces rich spectra from two sinusoidal oscillators. One oscillator modulates the instantaneous frequency of the other. The resulting spectrum has partials at the carrier frequency plus and minus every multiple of the modulating frequency, with amplitudes given by Bessel functions of the modulation index.

**Theorem.** For real numbers $I$ (the modulation index), $\omega_c$ (carrier) and $\omega_m$ (modulating angular frequency), and every real $t$,

$$\sin\big(\omega_c t + I \sin(\omega_m t)\big) = \sum_{n=-\infty}^{\infty} J_n(I)\, \sin\big((\omega_c + n\omega_m)\, t\big),$$

where $J_n$ is the Bessel function of the first kind of integer order $n$, and the series converges absolutely. Since $J_{-n}(I) = (-1)^n J_n(I)$, the lower sideband at $\omega_c - n\omega_m$ has amplitude $(-1)^n J_n(I)$ and the upper sideband at $\omega_c + n\omega_m$ has amplitude $J_n(I)$. A component at a negative frequency $\omega_c + n\omega_m < 0$ equals $-J_n(I) \sin(|\omega_c + n\omega_m|\, t)$, so it adds to the partial at $|\omega_c + n\omega_m|$ with reversed sign.

The identity follows from the generating function of the Bessel functions,

$$e^{\frac12 z (t - t^{-1})} = \sum_{m=-\infty}^{\infty} t^m J_m(z), \qquad z \in \mathbb C,\ t \ne 0,$$

with $t = e^{i\theta}$. This gives the Jacobi–Anger expansion $e^{i z \sin\theta} = \sum_m J_m(z) e^{i m \theta}$. Put $z = I$ and $\theta = \omega_m t$, multiply by $e^{i\omega_c t}$, and take imaginary parts, using that $J_m(I)$ is real for real $I$.

**Consequences.** If $\omega_c / \omega_m = N_1 / N_2$ with coprime positive integers $N_1, N_2$, every partial frequency $|\omega_c + n\omega_m|$ is an integer multiple of $\omega_0 = \omega_m / N_2 = \omega_c / N_1$, so the spectrum is harmonic with fundamental $\omega_0$. If $\omega_c / \omega_m$ is irrational, the partials are not all multiples of any common frequency. At $I = 0$ only the carrier remains, since $J_0(0) = 1$ and $J_n(0) = 0$ for $n \ne 0$. As $I$ grows, energy spreads to higher sidebands, while the total power $\sum_n J_n(I)^2$ stays $1$.

## Depends on

- [Bessel function of the first kind](../../../Analysis/special-functions/bessel-functions/bessel-j.md)

## Proof depends on

- [Bessel function of the first kind](../../../Analysis/special-functions/bessel-functions/bessel-j.md)

## Expansion

Derive absolute convergence of the Bessel expansion from its power series, apply Parseval’s identity on the circle, and check the grouping of harmonics when carrier and modulator frequencies are commensurate.

## Sources

- F. W. J. Olver et al. (eds.), *NIST Digital Library of Mathematical Functions*, Release 1.2.8 of 2026-09-15, [https://dlmf.nist.gov/](https://dlmf.nist.gov/). §10.12 (Generating Function and Associated Series), equation 10.12.1, and the section's note on setting t = e^{iθ} (Jacobi–Anger expansions); §10.4, equation 10.4.1 (J₋ₙ = (−1)ⁿJₙ).
- J. M. Chowning, "The synthesis of complex audio spectra by means of frequency modulation", *Journal of the Audio Engineering Society* 21(7) (1973), 526–534, [AES E-Library 1954](https://aes.org/publications/elibrary/elibrary-page/?id=1954). The frequency-modulation synthesis model and its Bessel-function sideband spectrum (attribution).
