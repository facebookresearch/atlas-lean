# Ermentrout–Kopell phase-locking theorem in chains of coupled oscillators

This node covers the phase-locking and frequency-plateau theorems of G. B. Ermentrout and N. Kopell (1984) and N. Kopell and G. B. Ermentrout (1986, 1990) for chains of weakly coupled nonlinear biological oscillators modeling central pattern generators (such as undulatory swimming in the lamprey spinal cord). Consider a chain of $N$ nearest-neighbor coupled phase oscillators $\theta_1, \dots, \theta_N \in \mathbb{S}^1$ with intrinsic frequencies $\omega_k$ and ascending/descending coupling functions $H^+, H^-$:

$$
\dot{\theta}_k = \omega_k + H^+(\theta_{k+1} - \theta_k) + H^-(\theta_{k-1} - \theta_k) \qquad (1 \le k \le N).
$$

Kopell and Ermentrout proved that:

1. In the continuum limit $N \to \infty$ with smooth frequency gradient $\omega(x)$ and non-odd coupling ($H^+(0) \ne 0$ or $H^-(0) \ne 0$, i.e., synaptic/non-diffusive coupling), the chain phase-locks into a traveling wave of *constant* intersegmental phase lag $\phi_k = \theta_{k+1} - \theta_k \approx \bar{\phi}$ (independent of frequency, matching lamprey fictive swimming), governed by a singularly perturbed viscous Burgers boundary-value problem whose boundary layers select the wave direction and speed.
2. When the frequency gradient exceeds an explicit critical threshold, global $1{:}1$ phase-locking breaks via saddle-node bifurcation into a staircase of locally synchronized *frequency plateaus*.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Phase-difference reduction of the $N$-oscillator nearest-neighbor chain to an $(N-1)$-dimensional ODE in $\phi_k = \theta_{k+1} - \theta_k$.
2. Proof of existence and asymptotic stability of a unique traveling-wave phase-locked solution for small frequency gradients and coupling that is not odd ($H^+(0) \ne 0$ or $H^-(0) \ne 0$, the condition of item 1; this is not an asymmetry condition, since symmetric coupling here means $H^+ = H^-$), including continuum viscous-Burgers boundary-layer matching (Kopell and Ermentrout, 1986, 1990).
3. Derivation of the breakdown threshold where global phase-locking disappears and splits into discrete frequency plateaus (Ermentrout and Kopell, 1984).

## Sources

- G. B. Ermentrout and N. Kopell, "Frequency plateaus in a chain of weakly coupled oscillators, I", *SIAM Journal on Mathematical Analysis* 15 (1984), 215–237.
- N. Kopell and G. B. Ermentrout, "Symmetry and phaselocking in chains of weakly coupled oscillators", *Communications on Pure and Applied Mathematics* 39 (1986), 623–660.
- N. Kopell and G. B. Ermentrout, "Phase transitions and other phenomena in chains of coupled oscillators", *SIAM Journal on Applied Mathematics* 50 (1990), 1014–1052.
