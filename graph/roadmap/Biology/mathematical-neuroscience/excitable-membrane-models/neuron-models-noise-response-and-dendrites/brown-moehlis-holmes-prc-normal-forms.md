# Brown-Moehlis-Holmes phase response curves of normal forms

The phase response curves of neural oscillators near their onset bifurcations are universal: proportional to $1 - \cos\theta$ near a saddle-node on invariant circle, a pure sinusoid near a supercritical Hopf bifurcation, and explicit shapes near Bautin and homoclinic points.

Let $\dot x = F(x, \lambda)$ on $\mathbb{R}^n$ have a hyperbolic stable limit cycle of period $T(\lambda)$ near one of the codimension-one onset bifurcations, with asymptotic phase $\theta \in [0, 2\pi)$ and infinitesimal phase response curve $Z(\theta) = \nabla\Theta(\gamma(\theta))$, the gradient of the asymptotic phase along the cycle, computed via the adjoint equation.

**Theorem (Brown, Moehlis and Holmes, 2004).** Under the hypotheses above, to leading order in the distance to the bifurcation the phase response curve (in the direction of the voltage-like coordinate) is

$$
Z(\theta) \simeq \begin{cases} \dfrac{c_{\mathrm{SNIC}}}{\omega}\,(1 - \cos\theta) & \text{saddle-node on invariant circle}, \\ \dfrac{c_{\mathrm{H}}}{\sqrt{\mu}}\, \sin(\theta - \phi_0) & \text{supercritical Hopf, cycle radius } \propto \sqrt{\mu}, \end{cases}
$$

where $\omega = 2\pi/T$, $\mu > 0$ is the distance past the Hopf point and $c_{\mathrm{SNIC}}, c_{\mathrm{H}}, \phi_0$ are constants of the normal form; near a Bautin point the PRC is again sinusoidal with amplitude set by the fold of cycles, and near a homoclinic saddle loop it is concentrated near the saddle passage with an exponential profile.

## Depends on

None.

## Proof depends on

- [Adjoint-equation characterization of the infinitesimal phase response curve](../../neural-fields-rate-networks-and-oscillators/mean-field-limits-and-neural-fields/macroscale-brain-networks/neural-phase-reduction/infinitesimal-prc-adjoint-characterization.md)
- [The theta model of type I excitability](../ermentrout-kopell-canonical-theta-model-for-type-i-excitability.md)
- [Planar Hopf normal form and first Lyapunov coefficient](../../../../Dynamics/smooth-dynamics/bifurcations-and-chaotic-attractors/planar-hopf-normal-form-and-first-lyapunov-coefficient.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Infinitesimal PRC via the adjoint equation along a limit cycle.
2. Explicit PRCs for the SNIC, supercritical Hopf, Bautin and homoclinic normal forms.
3. Scaling of PRC amplitudes with frequency or distance to bifurcation.

## Sources

- [E. Brown, J. Moehlis and P. Holmes, *On the phase reduction and response dynamics of neural oscillator populations*, Neural Comput. 16 (2004), 673-715](https://doi.org/10.1162/089976604322860668)
