# Wannier–Stark Ladder for Bloch Electrons in a Uniform Field

A one-band tight-binding chain in a uniform electric field has an exactly equally spaced, pure point spectrum whose eigenvectors are Bessel functions localized faster than exponentially, so every state oscillates with the Bloch period.

Let $J > 0$ and $\Delta > 0$, where $\Delta = eFa$ is the potential drop per lattice spacing $a$ in a field of strength $F$. On $\ell^2(\mathbb{Z})$ let $H$ be the self-adjoint operator, with domain $\{\psi : \sum_n n^2\lvert\psi(n)\rvert^2 < \infty\}$, given by

$$
(H\psi)(n) = -\frac{J}{2}\big(\psi(n+1) + \psi(n-1)\big) + \Delta\,n\,\psi(n).
$$

For $m \in \mathbb{Z}$ let $\psi_m(n) = J_{n-m}(J/\Delta)$, where $J_\nu$ is the Bessel function of the first kind of integer order $\nu$. Then:

1. each $\psi_m$ lies in the domain of $H$ and $H\psi_m = m\Delta\,\psi_m$;
2. $\{\psi_m\}_{m \in \mathbb{Z}}$ is an orthonormal basis of $\ell^2(\mathbb{Z})$, so the spectrum of $H$ is the Wannier–Stark ladder $\sigma(H) = \Delta\mathbb{Z}$, consisting of simple eigenvalues, and is pure point;
3. the eigenvectors are localized faster than exponentially:

    $$
    \lvert\psi_m(n)\rvert \le \frac{1}{\lvert n - m\rvert!}\left(\frac{J}{2\Delta}\right)^{\lvert n-m\rvert} \quad \text{for all } n, m \in \mathbb{Z};
    $$

4. (Bloch oscillations.) With $T_B = 2\pi\hbar/\Delta = h/(eFa)$, the propagator is periodic: $e^{-iHT_B/\hbar} = I$, so every state returns exactly to itself after time $T_B$.

## Context

Wannier–Stark localization and Bloch oscillations describe electrons in biased superlattices, cold atoms in tilted optical lattices and field-driven molecular crystals. For continuum multi-band models, Avron, Zak, Grossmann and Gunther showed that interband (Zener) tunneling turns the ladder of eigenvalues into a ladder of resonances, so the exact ladder here is a single-band phenomenon.

## Depends on

None.

## Proof depends on

None.

## Expansion

The eigenvalue equation is the Bessel three-term recurrence $J_{\nu-1}(x) + J_{\nu+1}(x) = \frac{2\nu}{x}J_\nu(x)$ with $x = J/\Delta$ and $\nu = n - m$, which gives $-\frac J2\big(\psi_m(n+1) + \psi_m(n-1)\big) = -(n-m)\Delta\,\psi_m(n)$. Orthonormality and completeness follow from the generating function $e^{\frac x2(z - 1/z)} = \sum_\nu J_\nu(x)z^\nu$, which shows that the matrix $\big(J_{n-m}(x)\big)_{n,m \in \mathbb{Z}}$ represents, in the Fourier basis, the unitary operator of multiplication by $e^{ix\sin\theta}$ on $L^2$ of the circle, giving $\sum_n J_{n}(x)J_{n+p}(x) = \delta_{p0}$ and completeness. The decay bound is the standard estimate $\lvert J_\nu(x)\rvert \le (\lvert x\rvert/2)^{\lvert\nu\rvert}/\lvert\nu\rvert!$ from the power series. Periodicity of the propagator follows from the spectral theorem since $e^{-im\Delta T_B/\hbar} = 1$ for all integers $m$. Prerequisites include integer-order Bessel functions with their recurrence, generating function and series bound, and the spectral theorem for operators with an orthonormal eigenbasis.

## Sources

- [G. H. Wannier, Wave functions and effective Hamiltonian for Bloch electrons in an electric field, Phys. Rev. 117 (1960) 432–439](https://doi.org/10.1103/PhysRev.117.432)
- [J. E. Avron, J. Zak, A. Grossmann, L. Gunther, Instability of the continuous spectrum: the N-band Stark ladder, J. Math. Phys. 18 (1977) 918–921](https://doi.org/10.1063/1.523359)
