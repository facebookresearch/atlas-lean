# Teramae-Tanaka common-noise phase synchronization of limit-cycle oscillators

Uncoupled identical limit-cycle oscillators driven by a weak common white noise synchronize locally: in the phase reduction the Lyapunov exponent of a small phase difference is $-\tfrac{\varepsilon^2}{2}$ times the mean of $Z'(\theta)^2$, negative for every non-constant phase sensitivity.

Let $\dot x = F(x) + \varepsilon\, \xi(t)$ for each of two identical systems with a hyperbolic stable limit cycle of frequency $\omega$, driven by the same white noise $\xi$ (Stratonovich) of intensity one, with $0 < \varepsilon \ll 1$, and let $Z(\theta)$ be the phase sensitivity function (in the noise direction) of the cycle, smooth, $2\pi$-periodic and not constant.

**Theorem (Teramae and Tanaka, 2004).** Under the hypotheses above, the phase reduction gives $d\theta = \omega\, dt + \varepsilon Z(\theta) \circ dW_t$ for each oscillator, and the Lyapunov exponent of a small phase difference is

$$
\Lambda = -\frac{\varepsilon^2}{2} \cdot \frac{1}{2\pi} \int_0^{2\pi} Z'(\theta)^2\, d\theta + O(\varepsilon^3) < 0 ,
$$

so common noise contracts small phase differences: for almost every noise path, two oscillators whose phase difference is small enough, with a threshold that may depend on the path, approach each other exponentially. No uniform deterministic neighbourhood of synchrony and no global synchronization from every pair of phases is claimed. For example $Z(\theta) = \cos 2\theta$ is allowed, and since $\theta \mapsto \theta + \pi$ maps solutions to solutions with the same noise, two oscillators started $\pi$ apart remain $\pi$ apart.

## Depends on

None.

## Proof depends on

- [Asymptotic phase map and Winfree isochrons of a neural limit-cycle oscillator](../../neural-fields-rate-networks-and-oscillators/mean-field-limits-and-neural-fields/macroscale-brain-networks/neural-phase-reduction/asymptotic-phase-and-winfree-isochrons.md)
- [Adjoint-equation characterization of the infinitesimal phase response curve](../../neural-fields-rate-networks-and-oscillators/mean-field-limits-and-neural-fields/macroscale-brain-networks/neural-phase-reduction/infinitesimal-prc-adjoint-characterization.md)
- [Itô's formula](../../../../Probability/stochastic-calculus/it-s-formula/ito-formula.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Stochastic phase reduction under weak common noise and the stationary phase density.
2. Lyapunov exponent of the linearized phase difference via the Ito correction.
3. Negativity for every non-constant phase sensitivity function.

## Sources

- [J. Teramae and D. Tanaka, *Robustness of the noise-induced phase synchronization in a general class of limit cycle oscillators*, Phys. Rev. Lett. 93 (2004), 204103](https://doi.org/10.1103/PhysRevLett.93.204103)
