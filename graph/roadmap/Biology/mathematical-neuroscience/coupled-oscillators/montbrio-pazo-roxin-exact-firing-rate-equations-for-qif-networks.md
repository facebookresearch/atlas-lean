# Exact firing-rate equations for networks of quadratic integrate-and-fire neurons

Consider $N$ globally coupled quadratic integrate-and-fire neurons $\dot V_j = V_j^2 + \eta_j + J r(t) + I(t)$, in units where time and voltage are rescaled to absorb the coefficients, with reset from $V_p$ to $V_r$ in the limit $V_p = -V_r \to \infty$, where $r$ is the population firing rate (fast synapses), $I$ a common input, and the excitabilities $\eta_j$ are drawn from a Lorentzian density with centre $\bar\eta$ and half-width $\Delta$. Montbrió, Pazó and Roxin (2015) show that, in the limit $N \to \infty$, the continuity equation for the density of membrane potentials conditioned on $\eta$ is solved exactly by Lorentzian conditional densities (the Lorentzian ansatz) with half-width $x(\eta, t) = \pi r(\eta, t)$ and centre $y(\eta, t)$. A nondegenerate Lorentzian law has no ordinary mean, so the mean membrane potential is defined as a principal value: at fixed $\eta$, $v(\eta, t) = \lim_{R \to \infty}\int_{-R}^{R} V\,\rho(V \mid \eta, t)\,dV$, which equals the centre $y(\eta, t)$, and $v(t) = \int v(\eta, t)\,g(\eta)\,d\eta$ averages these centres over the Lorentzian density $g$ of $\eta$; similarly $r(t) = \int r(\eta, t)\,g(\eta)\,d\eta$. Assume moreover that $w(\eta, t) = x(\eta, t) + i y(\eta, t)$ extends, for each $t$, to an analytic function of $\eta$ in the lower half-plane $\operatorname{Im}\eta < 0$ that is continuous up to the real axis and bounded there, so that the integrals against $g$ can be evaluated by closing the contour in the lower half-plane; a Lorentzian conditional density at every real $\eta$ does not by itself give this continuation. Under these conditions the firing rate $r$ and the mean membrane potential $v$ satisfy exactly the two ordinary differential equations

$$\dot r = \frac{\Delta}{\pi} + 2 r v, \qquad \dot v = v^2 + \bar\eta + J r + I(t) - \pi^2 r^2$$

(equations (12a) and (12b) of the source), obtained by evaluating the conditional centre and half-width at the pole $\eta = \bar\eta - i\Delta$ of the Lorentzian density: $\pi r + i v = w(\bar\eta - i\Delta, t)$.

## Expansion

1. Evaluate the outgoing voltage flux for the Lorentzian density to identify its half-width with $\pi r(\eta,t)$. Separately, show that the symmetric principal value of the conditional first moment equals the centre $y(\eta,t)$.
2. Specify when the lower-half-plane continuation and the growth control needed to close the contour hold for the conditional dynamics. The pole identity assumes a bounded continuation. Use the conditional flux and principal-value identities to identify $\pi r$ and $v$ with the real and imaginary parts of the pole value, then justify evaluating the complex time evolution there to obtain both real firing-rate equations.
3. State the conformal correspondence between the Lorentzian voltage density and the Ott–Antonsen phase density. Treat attraction separately: Section II E distinguishes the convergence result for excitability-independent $H$ from the evidence for the excitability-dependent $H$ of the theta-neuron network.
4. Characterize the unforced steady states in one statement and the bistability region and its saddle-node boundary in a separate statement.

## Depends on

- [Fast-synapse quadratic integrate-and-fire voltage transport](../fokker-planck-population-density-of-integrate-and-fire-neurons/fast-synapse-qif-voltage-transport.md)
- [Lorentzian ansatz for conditional voltage densities](../fokker-planck-population-density-of-integrate-and-fire-neurons/qif-lorentzian-voltage-ansatz.md)

## Proof depends on

- [Complex evolution of a Lorentzian conditional voltage density](../fokker-planck-population-density-of-integrate-and-fire-neurons/qif-lorentzian-riccati-equation.md)
- [Lorentzian excitability averaging at the lower pole](../fokker-planck-population-density-of-integrate-and-fire-neurons/qif-lorentzian-excitability-pole.md)

## Sources

- E. Montbrió, D. Pazó and A. Roxin, Macroscopic description for networks of spiking neurons, Phys. Rev. X 5 (2015), 021028, equations (1), (4)–(12). <https://arxiv.org/abs/1506.06581>
