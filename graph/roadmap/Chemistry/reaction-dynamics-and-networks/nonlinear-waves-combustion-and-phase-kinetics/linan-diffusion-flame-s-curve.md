# Liñán Activation-Energy Asymptotics of the Diffusion-Flame S-Curve

For large activation energy, counterflow diffusion flames fall into four asymptotic regimes, and the diffusion-flame reaction zone obeys a universal inner problem whose solvability threshold gives the extinction point of the S-shaped response curve.

Consider a steady counterflow diffusion flame with one-step Arrhenius kinetics, equal diffusivities and unit Lewis number, with fuel at $Z=1$ and oxidizer at $Z=0$, and let the activation energy tend to infinity. Let $\mathrm{Da}$ be the Damköhler number based on the strain rate. In the near-equilibrium diffusion-flame regime, introduce the stretched coordinate $\eta$ across the reaction zone, the scaled excess-reactant variable $y$, the reduced Damköhler number $\delta$ (proportional to $\mathrm{Da}$ times $e^{-E/(RT_f)}$ divided by the cube of the large Zeldovich-type parameter based on the Burke–Schumann flame temperature $T_f$), and the asymmetry parameter $\gamma \in (-1,1)$, which measures the imbalance of the leading-order heat fluxes from the sheet to the oxidizer and fuel sides.

(i) Regimes. Matched asymptotic expansions in inverse activation energy yield four distinguished limits as $\mathrm{Da}$ varies: a nearly frozen ignition regime, a partial-burning regime, a premixed-flame regime in which one reactant leaks through the reaction zone, and the near-equilibrium diffusion-flame regime close to the Burke–Schumann solution.

(ii) Inner problem. In the diffusion-flame regime, the leading-order reaction-zone structure is governed by the Liñán problem

$$
\frac{d^2y}{d\eta^2} = (y^2 - \eta^2)\, \exp\!\left( -\delta^{-1/3}(y + \gamma\eta) \right), \qquad \frac{dy}{d\eta} \to -1 \ (\eta\to-\infty), \quad \frac{dy}{d\eta} \to 1 \ (\eta\to+\infty).
$$

(iii) Extinction (numerical). Numerical solution of the Liñán problem in the source shows, for each $\gamma \in (-1,1)$, a value $\delta_E(\gamma)>0$ such that solutions are found exactly for $\delta \ge \delta_E(\gamma)$, with two solution branches merging at $\delta_E(\gamma)$; as $\delta\to\infty$ the problem tends to the reaction-sheet limit $y'' = y^2 - \eta^2$. The fold at $\delta_E$ is the upper turning point (extinction) of the S-shaped curve of flame temperature against $\mathrm{Da}$, and the nearly frozen branch ends at a lower turning point (ignition).

## Context

Liñán's analysis gives the standard explanation of why diffusion flames extinguish abruptly at high strain and ignite only at a different, lower strain, producing hysteresis. The universal inner problem is the building block of flamelet models with finite-rate extinction.

## Depends on

None.

## Proof depends on

None.

## Expansion

The outer solution is the Burke–Schumann flame sheet; departures of order inverse activation energy in temperature and reactant leakage are matched to an inner layer of comparable thickness in which convection is negligible and diffusion balances reaction, giving the Liñán problem after scaling with the Shvab–Zeldovich coupling functions. The extinction statement requires an existence and nonexistence analysis of this boundary-value problem: a shooting or degree argument in $\delta$, monotonicity of a suitable functional along the solution branch, and a turning-point lemma at $\delta_E(\gamma)$. The ignition turning point is obtained from a separate inner problem for weak reaction near the hot boundary. Parts (i) and (ii) are matched asymptotics; their rigorous justification needs uniform error estimates for the singularly perturbed counterflow problem, while (iii) needs the existence, nonexistence and fold structure for the Liñán problem, with $\delta_E(\gamma)$ known in closed form only through numerical correlations.

## Sources

- [A. Liñán, The asymptotic structure of counterflow diffusion flames for large activation energies, Acta Astronaut. 1 (1974) 1007–1039](https://doi.org/10.1016/0094-5765%2874%2990066-6)
