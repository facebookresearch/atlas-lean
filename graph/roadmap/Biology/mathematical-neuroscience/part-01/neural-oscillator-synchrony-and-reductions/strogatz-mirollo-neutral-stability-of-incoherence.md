# Strogatz-Mirollo neutral stability of incoherence in the Kuramoto model

In the continuum Kuramoto model the incoherent state has a continuous spectrum on the imaginary axis and at most one discrete eigenvalue; for an even unimodal frequency density this eigenvalue is positive exactly above the critical coupling, and below it incoherence is only neutrally stable.

Let $\partial_t \rho + \partial_\theta(\rho v) = 0$ for the density $\rho(\theta, \omega, t)$ of oscillators with natural frequency $\omega$ distributed with a continuous even density $g$ that is strictly decreasing on $[0, \infty)$ with $g(0) > 0$, and velocity $v = \omega + K r \sin(\psi - \theta)$ with $r e^{i\psi} = \iint e^{i\theta} \rho\, g\, d\theta\, d\omega$ and $K > 0$. Linearize about the incoherent state $\rho_0 = 1/(2\pi)$.

**Theorem (Strogatz and Mirollo, 1991).** Under the hypotheses above, the spectrum of the linearized operator consists of the continuous spectrum $\{-i\omega : \omega \in \operatorname{supp} g\}$ on the imaginary axis together with discrete eigenvalues $\lambda$ in the first Fourier mode solving

$$
1 = \frac{K}{2} \int_{-\infty}^{\infty} \frac{g(\omega)}{\lambda + i\omega}\, d\omega , \qquad \operatorname{Re}\lambda > 0 ;
$$

there is a unique such eigenvalue, real and positive, if and only if $K > K_c = 2/(\pi g(0))$, and none for $K < K_c$, so below threshold the incoherent state is neutrally stable (no eigenvalue with positive real part, but no exponential decay of perturbations in the full density).

## Depends on

None.

## Proof depends on

- [Mean-field Kuramoto critical coupling and square-root onset](../../../../Dynamics/smooth-dynamics/synchronization-and-collective-motion/mean-field-kuramoto-critical-coupling.md)
- [Mean-field Kuramoto self-consistency equation](../../../../Dynamics/smooth-dynamics/synchronization-and-collective-motion/mean-field-kuramoto-self-consistency-equation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Kinetic continuity equation, the incoherent solution and its Fourier-mode linearization.
2. Continuous spectrum and the dispersion relation for discrete eigenvalues.
3. Existence, uniqueness and sign of the discrete eigenvalue as K crosses K_c.

## Sources

- [S. H. Strogatz and R. E. Mirollo, *Stability of incoherence in a population of coupled oscillators*, J. Stat. Phys. 63 (1991), 613-635](https://doi.org/10.1007/BF01029202)
