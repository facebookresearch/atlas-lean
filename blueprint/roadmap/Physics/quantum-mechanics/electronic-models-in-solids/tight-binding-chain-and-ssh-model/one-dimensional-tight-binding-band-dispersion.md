# Dispersion and bandwidth of the one-dimensional nearest-neighbor tight-binding chain

In the one-dimensional nearest-neighbor tight-binding chain with spacing $a > 0$, on-site energy $\varepsilon_0$, and hopping $-t$ ($t > 0$), Bloch states give the dispersion $E(k) = \varepsilon_0 - 2t\cos(ka)$ on $[-\pi/a, \pi/a]$ with exact bandwidth $4t$.

**Theorem.** Let $a > 0$, $\varepsilon_0 \in \mathbb{R}$, and $t > 0$, and consider the translation-invariant nearest-neighbor tight-binding Hamiltonian $H$ on $\ell^2(\mathbb{Z};\mathbb{C})$ defined by

$$
(H\psi)_n = \varepsilon_0\psi_n - t(\psi_{n+1} + \psi_{n-1}), \qquad n \in \mathbb{Z}.
$$

**1. Fourier diagonalization and spectrum.** Given the plane-wave dispersion $E(k) = \varepsilon_0 - 2t\cos(ka)$ on the first Brillouin zone $[-\pi/a, \pi/a]$ (the zero-impurity specialization of the nearest-neighbor chain), the unitary discrete Fourier transform $\mathcal{F}$ from $\ell^2(\mathbb{Z})$ onto $L^2([-\pi/a, \pi/a], \frac{a}{2\pi}\,dk)$ conjugates $H$ to multiplication by $E(k)$:

$$
(\mathcal{F} H \mathcal{F}^{-1} \hat\psi)(k) = E(k)\hat\psi(k), \qquad E(k) = \varepsilon_0 - 2t\cos(ka).
$$

Consequently, the spectrum of $H$ on $\ell^2(\mathbb{Z})$ is purely continuous and equals the closed interval $[\varepsilon_0 - 2t, \varepsilon_0 + 2t]$.

**2. Extrema and exact bandwidth.** Over $k \in [-\pi/a, \pi/a]$, $E$ is even, strictly increasing on $[0, \pi/a]$, and strictly decreasing on $[-\pi/a, 0]$. It attains its unique minimum $E_{\min} = \varepsilon_0 - 2t$ at the zone center $k = 0$ and its maximum $E_{\max} = \varepsilon_0 + 2t$ at the zone boundaries $k = \pm\pi/a$. The exact bandwidth is

$$
W = E_{\max} - E_{\min} = (\varepsilon_0 + 2t) - (\varepsilon_0 - 2t) = 4t.
$$

If instead $t < 0$, the dispersion keeps the same formula with $E_{\min} = \varepsilon_0 - 2|t|$ at $k = \pm\pi/a$, $E_{\max} = \varepsilon_0 + 2|t|$ at $k = 0$, and bandwidth $4|t|$; if $t = 0$, the band collapses to the flat level $\varepsilon_0$ of width $0$.

## Context

Canonical single-band tight-binding dispersion in solid-state physics. On a finite periodic chain of $N \ge 1$ sites with Born–von Kármán boundary conditions $\psi_{n+N} = \psi_n$, the allowed momenta are the $N$ quantized values $k_m = \frac{2\pi m}{Na}$ lying in $[-\pi/a, \pi/a)$, whose eigenvalues sample the same curve $E(k_m)$.

## Depends on

- [Tight-binding chain with a single impurity site: bounded self-adjointness and free dispersion](../../postulates-of-finite-dimensional-quantum-mechani/tight-binding-impurity-chain.md)
- [First Brillouin zone](../../../../Geometry/discrete-geometry/part-02/reciprocal-lattices-and-brillouin-zones/first-brillouin-zone.md)

## Proof depends on

- [Tight-binding chain with a single impurity site: bounded self-adjointness and free dispersion](../../postulates-of-finite-dimensional-quantum-mechani/tight-binding-impurity-chain.md)

## Expansion

Substituting $\psi_k(n) = e^{ikna}$ into $(H\psi_k)_n$ gives

$$
(H\psi_k)_n = \big(\varepsilon_0 - t(e^{ika} + e^{-ika})\big)e^{ikna} = (\varepsilon_0 - 2t\cos(ka))\psi_k(n).
$$

Because $\cos$ maps $[-\pi, \pi]$ onto $[-1, 1]$ with $\cos(0) = 1$ and $\cos(\pm\pi) = -1$ and $t > 0$, the image of $[-\pi/a, \pi/a]$ is $[\varepsilon_0 - 2t, \varepsilon_0 + 2t]$ of width $4t$. Parseval's identity conjugates $H$ to multiplication by $E(k)$, whose essential range equals its continuous image.

## Sources

- N. W. Ashcroft and N. D. Mermin, *Solid State Physics* (Holt, Rinehart and Winston, 1976), Chapter 10, pp. 176–182.
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III (Basic Books, 2010), Section 13-2, [official online edition](https://www.feynmanlectures.caltech.edu/III_13.html).
- S. H. Simon, *The Oxford Solid State Basics* (Oxford University Press, 2013), Chapter 11, Section 11.2, pp. 103–106.
