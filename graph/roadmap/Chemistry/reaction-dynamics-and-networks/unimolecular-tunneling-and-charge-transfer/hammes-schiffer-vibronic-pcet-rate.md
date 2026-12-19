# Hammes-Schiffer Vibronically Nonadiabatic PCET Rate

For vibronically nonadiabatic proton-coupled electron transfer with a fixed proton donor–acceptor distance and a classical solvent, the golden-rule rate is a Boltzmann-weighted sum of Marcus-type terms, each weighted by the squared proton vibrational overlap.

Let $\mu$ and $\nu$ index reactant and product electron–proton vibronic states, with Boltzmann populations $P_\mu\ge 0$, $\sum_\mu P_\mu=1$. Assume the Condon approximation for the electron, so the vibronic coupling is $V_{\mu\nu}=V^{\mathrm{el}}S_{\mu\nu}$ with electronic coupling $V^{\mathrm{el}}$ and proton vibrational overlap $S_{\mu\nu}=\langle\phi^{\mathrm{I}}_\mu|\phi^{\mathrm{II}}_\nu\rangle$. Let $\Delta G^\circ_{\mu\nu}$ be the reaction free energy of the pair, $\lambda>0$ the solvent reorganization energy (taken equal for all pairs), $\beta=1/(k_BT)$, and fix the proton donor–acceptor distance.

**Statement.** (i) If each pair transfers by Fermi's golden rule and the solvent energy gap is Gaussian with the classical (high-temperature) Marcus line shape, then

$$
k=\sum_\mu P_\mu\sum_\nu\frac{|V^{\mathrm{el}}|^2|S_{\mu\nu}|^2}{\hbar}\sqrt{\frac{\pi}{\lambda k_BT}}\exp\!\Big(-\frac{(\Delta G^\circ_{\mu\nu}+\lambda)^2}{4\lambda k_BT}\Big),
$$

assuming the double series converges.

(ii) Isotope effect for displaced harmonic proton wells: suppose the only contributing pair is the ground pair $(0,0)$, the proton vibrational states are ground states of harmonic wells with the same force constant $f>0$ whose minima are separated by $d>0$, and $\Delta G^\circ_{00}$, $\lambda$ and $V^{\mathrm{el}}$ do not depend on the isotope. Then $|S_{00}|^2=\exp\big(-\sqrt{mf}\,d^2/(2\hbar)\big)$ for a particle of mass $m$, and the kinetic isotope effect is

$$
\frac{k_{\mathrm{H}}}{k_{\mathrm{D}}}=\exp\!\Big(\frac{\sqrt f\,d^2}{2\hbar}\big(\sqrt{m_{\mathrm{D}}}-\sqrt{m_{\mathrm{H}}}\big)\Big)>1\qquad(m_{\mathrm{D}}>m_{\mathrm{H}}).
$$

## Context

This rate expression is the basis of the theory of concerted proton-coupled electron transfer in enzymes, electrochemistry and solar-fuel catalysis. It explains large kinetic isotope effects through the mass dependence of proton vibrational overlaps.

## Depends on

None.

## Proof depends on

None.

## Expansion

For each pair, the golden-rule rate is $(2\pi/\hbar)|V_{\mu\nu}|^2$ times the thermally averaged Franck–Condon density, which for a classical Gaussian gap with reorganization energy $\lambda$ is $(4\pi\lambda k_BT)^{-1/2}\exp(-(\Delta G^\circ_{\mu\nu}+\lambda)^2/(4\lambda k_BT))$; multiplying gives the term, and averaging over initial states gives (i). For (ii), the overlap of two harmonic ground-state Gaussians of width parameter $m\omega/\hbar$ displaced by $d$ is $\exp(-m\omega d^2/(4\hbar))$, and $m\omega=\sqrt{mf}$. The full Soudackov–Hammes-Schiffer expression additionally averages over fluctuations of the proton donor–acceptor distance, giving gating factors in the overlaps; deriving it requires the time-correlation-function form of the golden rule, the short-time (classical) solvent approximation, and Gaussian integrals over the distance mode.

## Sources

- [A. Soudackov and S. Hammes-Schiffer, Derivation of rate expressions for nonadiabatic proton-coupled electron transfer reactions in solution, J. Chem. Phys. 113 (2000) 2385–2396](https://doi.org/10.1063/1.482053)
