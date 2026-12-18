# Julicher-Prost spontaneous oscillations of elastically coupled motors

A large motor ensemble attached to an elastic element becomes unstable through a Hopf bifurcation when its activity reaches a stiffness-dependent threshold at which the motor response balances spring and friction at a real frequency, producing spontaneous oscillations.

Let the mean-field motor ensemble of the cooperative two-state model, with activity $\Omega\ge0$ and friction $\xi>0$, pull against a spring of stiffness $K>0$, and let $\chi_\Omega(\omega)$ be the linear response of the mean motor force to a small imposed displacement $\varepsilon e^{i\omega t}$, so that small perturbations proportional to $e^{\lambda t}$ satisfy $K+\lambda\xi=\chi_\Omega(-i\lambda)$. Suppose, as in the source's model, that at $\Omega=\Omega_c(K)$ this equation has a simple pair of roots $\lambda=\pm i\omega_c$, $\omega_c>0$, crossing into the right half-plane with nonzero speed as $\Omega$ increases, all other roots having negative real part.

**Theorem (Julicher and Prost, 1997).** Under the hypotheses above the stationary state is stable for $\Omega$ slightly below $\Omega_c$ and unstable above, and the critical frequency satisfies

$$
\operatorname{Re}\chi_{\Omega_c}(\omega_c)=K,\qquad \operatorname{Im}\chi_{\Omega_c}(\omega_c)=\omega_c\,\xi .
$$

If the first Lyapunov coefficient is negative, stable spontaneous oscillations with frequency near $\omega_c$ bifurcate for $\Omega$ slightly above $\Omega_c$.

## Depends on

None.

## Proof depends on

- [Statement of the local Hopf bifurcation theorem on ℝᴺ](../../../systems-biology/regulatory-and-signalling-circuits/three-variable-repressilator/hopf-bifurcation-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Mean-field motor ensemble coupled to an elastic element and its activity-dependent linear response function
2. Dispersion relation for small perturbations and the conditions for a simple, transversally crossing pair of imaginary roots
3. Hopf bifurcation, oscillation frequency and the nonlinear condition for stable spontaneous oscillations

## Sources

- [F. Julicher and J. Prost, *Spontaneous oscillations of collective molecular motors*, Phys. Rev. Lett. 78 (1997), 4510-4513](https://doi.org/10.1103/PhysRevLett.78.4510)
