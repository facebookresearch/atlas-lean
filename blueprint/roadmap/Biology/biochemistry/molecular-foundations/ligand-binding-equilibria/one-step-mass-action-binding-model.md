# One-step mass-action ligand-binding model

Ideal reversible 1:1 binding $R + L \rightleftharpoons RL$ of a ligand to a single uniform class of independent receptor sites is defined by mass-action association and dissociation kinetics, concentration-valued equilibrium constants, and receptor and ligand conservation laws.

**Equilibrium model.** Fix a total receptor site concentration $R_T > 0$ and a concentration-valued equilibrium dissociation constant $K_d > 0$ (equivalently, association constant $K = 1/K_d > 0$). Under ideal mass action for one class of identical, independent sites (counted per site), nonnegative concentrations $[R] \ge 0$ (free receptor), $[L] \ge 0$ (free ligand), and $[RL] \ge 0$ (complex) form a **binding equilibrium** when they satisfy

$$
K_d\,[RL] = [R]\,[L], \qquad [R] + [RL] = R_T.
$$

The **fractional occupancy** of receptor sites is $\theta = [RL] / R_T$. When a total ligand concentration $L_T \ge 0$ is prescribed, the **closed-system (depletion) equilibrium** additionally imposes ligand conservation

$$
[L] + [RL] = L_T,
$$

and for $L_T > 0$ the **ligand depletion** is $\delta = [RL] / L_T$.

**Kinetic model and clamped-ligand specialization.** Fix an association rate constant $k_{\mathrm{on}} > 0$ and a dissociation rate constant $k_{\mathrm{off}} > 0$, with equilibrium dissociation constant $K_d = k_{\mathrm{off}} / k_{\mathrm{on}} > 0$. Under one-step mass-action kinetics with receptor conservation $[R](t) = R_T - [RL](t)$, the complex concentration $[RL](t)$ satisfies

$$
\frac{d[RL]}{dt} = k_{\mathrm{on}}\,[R](t)\,[L](t) - k_{\mathrm{off}}\,[RL](t), \qquad t \ge 0.
$$

Under the **clamped-ligand (pseudo-first-order)** assumption, the free ligand concentration is held identically constant at $[L](t) \equiv c \ge 0$ for all $t \ge 0$, reducing the rate equation to the constant-input linear relaxation equation

$$
\frac{d[RL]}{dt} = k_{\mathrm{on}}\,c\,R_T - (k_{\mathrm{on}}\,c + k_{\mathrm{off}})\,[RL](t), \qquad t \ge 0,
$$

with observed relaxation rate $k_{\mathrm{obs}} = k_{\mathrm{on}} c + k_{\mathrm{off}} > 0$.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Equilibrium occupancy of one class of independent binding sites](single-class-binding-isotherm.md) solves the equilibrium model in terms of free ligand $[L]$.
- [Exact equilibrium binding under ligand depletion](exact-binding-under-ligand-depletion.md) solves the closed-system equilibrium in terms of $R_T$ and $L_T$.
- [Pseudo-first-order approach to binding equilibrium](pseudo-first-order-approach-to-binding-equilibrium.md) solves the clamped-ligand kinetic equation.
- [Two-ligand competitive mass-action binding model](two-ligand-competitive-binding-model.md) extends the equilibrium model to two mutually exclusive ligands.

## Sources

- E. C. Hulme and M. A. Trevethick, "Ligand binding assays at equilibrium: validation and interpretation", *British Journal of Pharmacology* 161(6) (2010), 1219–1237, <https://doi.org/10.1111/j.1476-5381.2009.00604.x> (PMC3000649): sections "Saturation binding studies" ($k_{\mathrm{on}}[R][L] = k_{\mathrm{off}}[RL]$, $K$, $K_d$, $[R] + [RL] = [R_T]$), "Time-course of binding and dissociation" ($d[RL]/dt = k_{\mathrm{on}}[R][L] - k_{\mathrm{off}}[RL]$, $k_{\mathrm{obs}} = k_{\mathrm{on}}[L] + k_{\mathrm{off}}$), and "The effect of radioligand depletion on tracer association and equilibrium binding" ($[L] + [RL] = [L_T]$, $\delta = [RL]/[L_T]$).
- I. Jarmoskaite, I. AlSadhan, P. P. Vaidyanathan and D. Herschlag, "How to measure and evaluate binding affinities", *eLife* 9 (2020), e57264, <https://doi.org/10.7554/eLife.57264> (PMC7452723): sections "Vary incubation time to test for equilibration" (Eq. (1)) and "Avoid the titration regime" (Eqs. (4a)–(5)), and Appendix 1 ($K_D = k_{\mathrm{off}}/k_{\mathrm{on}}$).
