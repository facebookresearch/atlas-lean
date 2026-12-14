# Methane–OH coupled oxidation and perturbation lifetime amplification factor

If methane is removed only by OH at rate $k[\mathrm{OH}]M$ and OH depends on methane through $[\mathrm{OH}] = G(M)$ with $s = -d\ln G/d\ln M$ at steady state satisfying $0 < s < 1$, small perturbations decay with lifetime $\tau_{\mathrm{pert}} = \tau_{\mathrm{ss}}/(1 - s)$, strictly longer than the steady-state lifetime $\tau_{\mathrm{ss}}$.

**Setting.** Let $M(t) > 0$ be the global methane burden, $E > 0$ its constant source, and $k > 0$ the rate coefficient of $\mathrm{CH_4} + \mathrm{OH}$ at a fixed effective temperature. Assume OH adjusts instantly to methane, $[\mathrm{OH}] = G(M)$ with $G$ positive and continuously differentiable on $(0, \infty)$, so that

$$
\frac{dM}{dt} = E - k\,G(M)\,M.
$$

Let $M_{\mathrm{ss}} > 0$ be a steady state, $E = kG(M_{\mathrm{ss}})M_{\mathrm{ss}}$, with steady-state (burden-over-loss) lifetime $\tau_{\mathrm{ss}} = M_{\mathrm{ss}}/E = 1/(kG(M_{\mathrm{ss}}))$, and define the OH feedback sensitivity

$$
s = -\frac{d\ln G}{d\ln M}\bigg|_{M_{\mathrm{ss}}} = -\frac{M_{\mathrm{ss}}G'(M_{\mathrm{ss}})}{G(M_{\mathrm{ss}})}.
$$

**Theorem.** The linearization at $M_{\mathrm{ss}}$ is $d\,\delta M/dt = -(1 - s)\,\delta M/\tau_{\mathrm{ss}}$. If $s < 1$, the steady state is linearly stable and perturbations decay as $e^{-t/\tau_{\mathrm{pert}}}$ with

$$
\tau_{\mathrm{pert}} = \frac{\tau_{\mathrm{ss}}}{1 - s},
$$

and $\tau_{\mathrm{pert}} > \tau_{\mathrm{ss}}$ exactly when $0 < s < 1$. With additional first-order sinks of combined frequency $k_o > 0$ (soils, stratospheric loss) and $\tau_{\mathrm{ss}}^{-1} = kG(M_{\mathrm{ss}}) + k_o$, the signed linearized decay rate becomes $\lambda = kG(M_{\mathrm{ss}})(1 - s) + k_o$; perturbations decay exactly when $\lambda > 0$, that is $s < 1 + k_o/(kG(M_{\mathrm{ss}}))$, with $\tau_{\mathrm{pert}} = 1/\lambda > \tau_{\mathrm{ss}}$ when moreover $s > 0$. For $\lambda < 0$ the linearization grows, and at $\lambda = 0$ it does not decide stability.

*Proof.* The derivative of the loss $L(M) = kG(M)M$ is $L'(M) = kG(M) + kMG'(M) = kG(M)\left(1 + MG'(M)/G(M)\right)$, which at $M_{\mathrm{ss}}$ equals $(1 - s)/\tau_{\mathrm{ss}}$. Linearizing $dM/dt = E - L(M)$ gives the stated equation, whose solution decays exactly when $L'(M_{\mathrm{ss}}) > 0$. The extra sinks add $k_oM$ to $L$ and $k_o$ to $L'$.

**Example.** Let the box have fixed volume $V > 0$, so the methane concentration is $M/V$ in consistent amount units, and let OH be in steady state between a fixed production $P > 0$ (amount per volume per time) and loss to methane and to other species, $G(M) = P/(kM/V + \ell)$ with $\ell > 0$ the OH loss frequency to everything else (mostly CO). Then the loss $kG(M)M = kPM/(kM/V + \ell)$ increases strictly from $0$ toward $PV$, so a steady state exists exactly when $0 < E < PV$, and at it $s = (kM_{\mathrm{ss}}/V)/(kM_{\mathrm{ss}}/V + \ell) \in (0, 1)$. Adding methane depletes OH and lengthens its own lifetime, so a methane pulse persists longer than $\tau_{\mathrm{ss}}$ suggests; this amplification enters methane's global warming potential. The instantaneous-OH assumption is accurate because OH lives about a second, but real OH chemistry also recycles radicals, which the example omits. This is a scalar reduction; Prather's eigenmode analysis of a simplified coupled methane–CO–OH box also obtains a perturbation response time longer than the steady-state lifetime, without asserting equality with $\tau_{\mathrm{ss}}/(1 - s)$ for arbitrary $G$.

## Depends on

- [Steady-state atmospheric lifetime and harmonic sum of parallel sinks](../atmospheric-composition-and-lifetimes/steady-state-atmospheric-lifetime-and-parallel-sinks.md)
- [Primary tropospheric hydroxyl radical production via O(1D) branching](hydroxyl-radical-primary-production-and-oxidizing-capacity.md)

## Proof depends on

- [Steady-state atmospheric lifetime and harmonic sum of parallel sinks](../atmospheric-composition-and-lifetimes/steady-state-atmospheric-lifetime-and-parallel-sinks.md)

## Sources

- M. J. Prather, Lifetimes and eigenstates in atmospheric chemistry, Geophys. Res. Lett. 21 (1994), 801–804, [DOI:10.1029/94GL00840](https://doi.org/10.1029/94GL00840)
- M. J. Prather, Time scales in atmospheric chemistry: Theory, GWPs for CH4 and CO, and runaway growth, Geophys. Res. Lett. 23 (1996), 2597–2600, [DOI:10.1029/96GL02371](https://doi.org/10.1029/96GL02371)
- J. H. Seinfeld and S. N. Pandis, Atmospheric Chemistry and Physics, 3rd ed., Wiley (2016), Section 6.4
