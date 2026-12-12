# Strogatz-Mirollo-Matthews Landau damping below the synchronization threshold

Below the synchronization threshold of the continuum Kuramoto model, the order parameter of a perturbed incoherent state still decays to zero even though the spectrum is purely continuous, a relaxation mechanism analogous to Landau damping in plasmas.

Let the continuum Kuramoto model have an even unimodal frequency density $g$ with $g(0) > 0$ that extends analytically to a strip $|\operatorname{Im}\omega| < \gamma_0$ and is integrable along every horizontal line in it, uniformly on closed substrips; let $0 < K < K_c = 2/(\pi g(0))$, and consider the linearized evolution about the incoherent state of a perturbation whose first angular Fourier coefficient $\eta_0(\omega)$ is such that $\eta_0 g$ extends analytically to the strip $|\operatorname{Im}\omega| < b$ for some $0 < b \le \gamma_0$, with the same integrability. Let $r(t) \in \mathbb{C}$ be the complex order parameter of the perturbation.

**Theorem (Strogatz, Mirollo and Matthews, 1992).** Under the hypotheses above, the Laplace transform of $r$ is $\hat r(\lambda) = N(\lambda)/\Lambda(\lambda)$, where $N$ is the transform built from $\eta_0 g$ and $\Lambda(\lambda) = 1 - \frac{K}{2} \int g(\omega) (\lambda + i\omega)^{-1} d\omega$ is the dispersion function; $N$ continues analytically into $\operatorname{Re}\lambda > -b$ and $\Lambda$ into $\operatorname{Re}\lambda > -\gamma_0$. If $\gamma \in (0, b)$ is such that the continuation of $\Lambda$ has no zero with $\operatorname{Re}\lambda \ge -\gamma$, then

$$
|r(t)| \le C_\gamma\, e^{-\gamma t} \qquad (t \ge 0) \quad \text{for some } C_\gamma > 0 ,
$$

although the perturbation of the full density does not decay. The rate depends on the data as well as on $g$. For the Lorentzian density $g(\omega) = \Delta/(\pi(\omega^2 + \Delta^2))$ one has $\gamma_0 = \Delta$ and $\Lambda(\lambda) = 1 - K/(2(\lambda + \Delta))$, with single zero $\lambda = -(\Delta - K/2)$, so the bound holds for every $\gamma < \min(b, \Delta - K/2)$. The rate $\Delta - K/2$ is reached only for data with $b > \Delta - K/2$; for data whose nearest singularities lie at distance $b < \Delta - K/2$ the decay is governed by those singularities, for example exactly $e^{-bt}$ up to a constant for a simple uncancelled pole and $t e^{-bt}$ for a double pole.

## Depends on

- [Strogatz-Mirollo neutral stability of incoherence in the Kuramoto model](strogatz-mirollo-neutral-stability-of-incoherence.md)

## Proof depends on

- [Strogatz-Mirollo neutral stability of incoherence in the Kuramoto model](strogatz-mirollo-neutral-stability-of-incoherence.md)
- [Argument principle for a simple closed curve](../../../../Analysis/complex-analysis/cauchy-theory/argument-principle/argument-principle.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Linearized order-parameter evolution via the Laplace transform.
2. Analytic continuation of the dispersion function and location of its zeros in Re lambda < 0.
3. Exponential decay of r(t) despite the continuous spectrum, and the Lorentzian example.

## Sources

- [S. H. Strogatz, R. E. Mirollo and P. C. Matthews, *Coupled nonlinear oscillators below the synchronization threshold: relaxation by generalized Landau damping*, Phys. Rev. Lett. 68 (1992), 2730-2733](https://doi.org/10.1103/PhysRevLett.68.2730)
