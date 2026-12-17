# Global existence versus synchronous blow-up in noisy leaky integrate-and-fire Fokker-Planck PDEs

For the coupled excitatory–inhibitory nonlinear noisy leaky integrate-and-fire (NNLIF) Fokker–Planck system, it is open whether solutions exist globally whenever both firing rates stay bounded, that is, whether blow-up can occur only through divergence of a firing rate, as holds for a single population.

**Parameters.** Fix reset and firing potentials $V_R<V_F$ (after the voltage shift of Cáceres and Schneider), an external excitatory frequency $\nu_{E,\mathrm{ext}}\ge 0$, and constants $b^\alpha_k\ge 0$ and $d^\alpha_k\ge 0$ for $\alpha,k\in\{E,I\}$ (in the source $b^\alpha_k=C_kJ^\alpha_k$ and $d^\alpha_k=C_k(J^\alpha_k)^2$ with connection numbers $C_k$ and synaptic strengths $J^\alpha_k$). The drift and diffusion coefficients are

$$h^\alpha(v,N_E,N_I)=-v+b^\alpha_EN_E-b^\alpha_IN_I+(b^\alpha_E-b^E_E)\,\nu_{E,\mathrm{ext}},\qquad a_\alpha(N_E,N_I)=d^\alpha_E\,\nu_{E,\mathrm{ext}}+d^\alpha_EN_E+d^\alpha_IN_I .$$

As an added hypothesis (not part of the source's model), assume $a_\alpha\ge a_m>0$ for some constant $a_m$; it holds, for example, when $d^\alpha_E\nu_{E,\mathrm{ext}}>0$ for $\alpha=E,I$.

**System.** For $\alpha\in\{E,I\}$, probability densities $\rho_\alpha(v,t)$ on $(-\infty,V_F]$ with firing rates $N_\alpha(t)\ge 0$ evolve by

$$\partial_t\rho_\alpha+\partial_v\bigl[h^\alpha(v,N_E,N_I)\,\rho_\alpha\bigr]-a_\alpha(N_E,N_I)\,\partial_v^2\rho_\alpha=N_\alpha(t)\,\delta(v-V_R),\qquad N_\alpha(t)=-a_\alpha(N_E,N_I)\,\partial_v\rho_\alpha(V_F,t),$$

with $\rho_\alpha(V_F,t)=0$, $\rho_\alpha(-\infty,t)=0$, initial densities $\rho^0_\alpha\ge 0$ of unit mass, and conservation of $\int_{-\infty}^{V_F}\rho_\alpha\,dv=1$. Each component is a population density equation of the type on the linked Fokker–Planck page. A classical solution on $[0,T)$ is a pair of densities that are $C^{2,1}$ away from $v=V_R$, continuous across $V_R$, with continuous firing rates on $[0,T)$; it is maximal on $[0,T^*)$ if it does not extend as a classical solution beyond $T^*$.

**Question.** For every choice of the parameters above with $a_\alpha\ge a_m>0$, and every maximal classical solution on $[0,T^*)$ with $T^*<\infty$, must $\sup_{t<T^*}\bigl(N_E(t)+N_I(t)\bigr)=\infty$?

## What would settle it

A continuation criterion for the coupled system proving that classical solutions extend as long as both firing rates remain bounded, or parameters and a maximal classical solution with $T^*<\infty$ along which both firing rates stay bounded.

## Status

Status (as of 2026-12-12): Open problem as posed by Cáceres and Schneider (2017, Section 3, paragraph preceding Theorem 3.1 of arXiv:1602.05604v2). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

Cáceres and Schneider recall that for one population "if the firing rate is bounded for every time, then there exists a global solution in time", and write: "It could be natural to think that an analogous criterion should hold in a coupled network, although its proof seems much more complicated and remains as an open problem." The model and the coefficients above are their equations (2.5)–(2.9) in arXiv:1602.05604v2, and they prove that the coupled system can blow up in finite time. For one population, Carrillo, González, Gualdani and Schonbek proved local well-posedness of classical solutions with a blow-up criterion and global classical solutions for inhibitory networks; Cáceres, Carrillo and Perthame proved that excitatory networks blow up for initial data concentrated near the firing potential, a result stated on the existing page [Finite-time blow-up of excitatory noisy integrate-and-fire networks](nonlinear-noisy-integrate-and-fire-population-model/not-exists-global-weak-solution.md). Carrillo, Perthame, Salort and Smets proved a priori bounds on the firing rate for small connectivity.

## Depends on

- [Fokker–Planck equation for a population of leaky integrate-and-fire neurons](../../fokker-planck-population-density-of-integrate-and-fire-neurons/fokker-planck-equation-for-a-population-of-leaky-integrate-and-fire-neurons.md)

## Proof depends on

None.

## Expansion

A formal statement fixes the parameters $V_R<V_F$, $\nu_{E,\mathrm{ext}}$, $b^\alpha_k$, $d^\alpha_k$ with the bound $a_\alpha\ge a_m>0$, defines the coefficients $h^\alpha$ and $a_\alpha$ above, classical solutions of the coupled system with firing rates given by the boundary fluxes, and maximal existence times. The open problem is the proposition `∀ params, ∀ sol : MaximalClassicalSolution params, sol.Tstar < ⊤ → ¬ BddAbove ((fun t => sol.N_E t + sol.N_I t) '' Set.Iio sol.Tstar)`.

## Sources

- M. J. Cáceres and R. Schneider, *Blow-up, steady states and long time behaviour of excitatory-inhibitory nonlinear neuron models*, Kinetic and Related Models 10 (2017), 587–612; equations (2.5)–(2.9) and Section 3 in arXiv:1602.05604v2. <https://doi.org/10.3934/krm.2017024>
- J. A. Carrillo, M. d. M. González, M. P. Gualdani and M. E. Schonbek, *Classical solutions for a nonlinear Fokker-Planck equation arising in computational neuroscience*, Communications in Partial Differential Equations 38 (2013), 385–409. <https://doi.org/10.1080/03605302.2012.747536>
- M. J. Cáceres, J. A. Carrillo and B. Perthame, *Analysis of nonlinear noisy integrate & fire neuron models: blow-up and steady states*, The Journal of Mathematical Neuroscience 1 (2011), 7. <https://doi.org/10.1186/2190-8567-1-7>
- J. A. Carrillo, B. Perthame, D. Salort and D. Smets, *Qualitative properties of solutions for the noisy integrate and fire model in computational neuroscience*, Nonlinearity 28 (2015), 3365–3388. <https://doi.org/10.1088/0951-7715/28/9/3365>
