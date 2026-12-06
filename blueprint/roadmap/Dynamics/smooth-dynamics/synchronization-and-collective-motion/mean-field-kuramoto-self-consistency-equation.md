# Mean-field Kuramoto self-consistency equation

In the continuum ($N \to \infty$) Kuramoto model with an even probability density $g$ of natural frequencies and coupling $K > 0$, stationary partially synchronized states with constant order-parameter modulus $r \in [0, 1]$ and rotating frame $\psi = 0$ are determined by Kuramoto's locked-oscillator integral self-consistency equation $r = \Phi_K(r)$.

## Definition

Let $g : \mathbb{R} \to [0, \infty)$ be an even continuous probability density ($\int_{-\infty}^{\infty} g(\omega)\, d\omega = 1$, $g(-\omega) = g(\omega)$) and let $K > 0$. In the continuum mean-field Kuramoto continuity equation in the frame rotating at the mean frequency $0$, oscillators with $|\omega| \le K r$ lock at the stable phase $\theta^*(\omega) = \arcsin(\omega / (K r)) \in [-\pi/2, \pi/2]$.

The **Kuramoto self-consistency map** $\Phi_K : [0, 1] \to [0, \infty)$ is defined by

$$
\Phi_K(r) = K r \int_{-\pi/2}^{\pi/2} \cos^2\theta\, g(K r \sin\theta)\, d\theta \qquad (r \in [0, 1]).
$$

A constant $r \in [0, 1]$ solves the **mean-field Kuramoto self-consistency equation** if $r = \Phi_K(r)$. The incoherent state $r = 0$ is always a solution; a nontrivial partially synchronized branch ($r > 0$) solves the reduced integral equation

$$
1 = K \int_{-\pi/2}^{\pi/2} \cos^2\theta\, g(K r \sin\theta)\, d\theta.
$$

*Remark (background, not stated by the cited sources).* In the same setting, drifting oscillators with $|\omega| > K r$ distribute with stationary density proportional to $|\omega - K r \sin\theta|^{-1}$ and contribute $0$ to the order parameter by symmetry of $g$.

## Depends on

- [Kuramoto complex order parameter and mean-field form](kuramoto-order-parameter-and-mean-field-form.md)
- [Ott–Antonsen invariant manifold for globally coupled phase oscillators](../../../Biology/mathematical-neuroscience/coupled-oscillators/ott-antonsen-invariant-manifold-for-globally-coupled-phase-oscillators.md)

## Proof depends on

None.

## Sources

- Y. Kuramoto, [*Chemical Oscillations, Waves, and Turbulence*](https://doi.org/10.1007/978-3-642-69689-3), Springer, 1984, Chapter 5, Section 5.6.
- S. H. Strogatz, ["From Kuramoto to Crawford: exploring the onset of synchronization in populations of coupled oscillators"](https://doi.org/10.1016/S0167-2789(00)00094-4), *Physica D* 143 (2000), no. 1–4, 1–20, Section 3, Equations (3.9)–(3.15).
- J. A. Acebrón, L. L. Bonilla, C. J. Pérez Vicente, F. Ritort, and R. Spigler, ["The Kuramoto model: A simple paradigm for synchronization phenomena"](https://doi.org/10.1103/RevModPhys.77.137), *Reviews of Modern Physics* 77 (2005), no. 1, 137–185, Section II.B.
