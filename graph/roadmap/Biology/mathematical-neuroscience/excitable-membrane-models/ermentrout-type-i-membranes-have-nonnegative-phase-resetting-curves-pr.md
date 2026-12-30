# Type I membranes have nonnegative phase-resetting curves

Ermentrout (1996) studies the infinitesimal phase-resetting curve, or response function, of a membrane oscillator near the onset of repetitive firing; the response function is the periodic solution of the adjoint of the linearization about the stable limit cycle (the source credits this characterization to Ermentrout and Kopell 1991). For type I membranes, in which repetitive firing arises through a saddle-node bifurcation on an invariant circle (the Connor model, and the Morris–Lecar model in its type I regime), reduction near the critical current to the normal form $\dot\theta = f(\theta) + g(\theta) S(t)$ with $f(\theta) = q(1 - \cos\theta) + c(1 + \cos\theta)$, $q > 0$, $c > 0$, and $g(\theta) = 1 + \cos\theta$ gives the response function $\omega\, g(\theta)/f(\theta) \ge 0$ with $\omega = 2\sqrt{qc}$; in the time phase $\varphi = \omega t \in [0, 2\pi)$, with $\varphi = 0$ at the spike $\theta = \pi$, it is $Z(\varphi) = K(1 - \cos\varphi)$ with $K = \sqrt{q/c} > 0$. Hence every type I membrane oscillator near the critical current has a nonnegative infinitesimal phase-resetting curve: a small brief excitatory input can advance the next spike but cannot delay it. For a membrane that begins to oscillate through a supercritical Hopf bifurcation, the oscillation near onset is sinusoidal and the response function has the form $Z(t) = Z_1 \cos\omega t + Z_2 \sin\omega t$, which takes both signs (type II resetting).

## Depends on

- [Asymptotic phase of a hyperbolically stable neural limit cycle](../neural-fields-rate-networks-and-oscillators/mean-field-limits-and-neural-fields/macroscale-brain-networks/neural-phase-reduction/asymptotic-phase-and-winfree-isochrons.md) — phase in units of time, modulo the period.

## Proof depends on

- [Adjoint characterization of the phase gradient](../neural-fields-rate-networks-and-oscillators/mean-field-limits-and-neural-fields/macroscale-brain-networks/neural-phase-reduction/infinitesimal-prc-adjoint-characterization.md) — uniqueness of the periodic adjoint with unit pairing against the cycle velocity for a $C^2$ oscillator with a hyperbolically stable cycle.
- [The theta model of type I excitability](ermentrout-kopell-canonical-theta-model-for-type-i-excitability.md) — the half-angle substitution, reset at $\theta=\pi$ and period for $q=1$ and positive constant input.
- [Principal real arctangent](../../../Analysis/special-functions/elementary-transcendental-functions/principal-real-arctangent/the-inverse-tangent-between-its-nearest-poles.md) — the branch with values in $(-\pi/2,\pi/2)$ used to recover elapsed time between spikes.

## Expansion

1. The model: one-parameter families of membrane equations with a stable limit cycle, and the response function as the normalized periodic solution of the adjoint linearized equation.
2. The type I case: the singular-perturbation and averaging reduction near the saddle-node on the circle to the normal form above, and the computation $Z(\varphi) = K(1 - \cos\varphi)$, $K = \sqrt{q/c}$, in the time phase $\varphi$ by the substitution $V = \tan(\theta/2)$ and trigonometric identities.
3. The type II case: the adjoint of a small sinusoidal oscillation at a supercritical Hopf bifurcation.
4. The canonical phase interaction functions and the consequences for synchrony of weakly coupled type I oscillators, as separate statements.
5. Identify the excitatory current direction and express its scalar response in angular phase. Justify the transfer of the type I sign from the normal form to the full membrane, including at the spike phase.
6. For type II resetting, show that the projection onto the current direction gives coefficients $Z_1,Z_2$ that do not both vanish.

## Sources

- G. B. Ermentrout, Type I membranes, phase resetting curves, and synchrony, Neural Comput. 8 (1996), 979–1001. <https://doi.org/10.1162/neco.1996.8.5.979>
