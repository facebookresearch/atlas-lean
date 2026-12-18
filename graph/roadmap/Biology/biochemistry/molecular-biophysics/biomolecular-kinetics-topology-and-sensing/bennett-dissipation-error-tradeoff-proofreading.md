# Bennett theorem: copying error and dissipation trade off in proofreading, with error reducible below the equilibrium bound only at a free-energy cost

Template copying at thermodynamic equilibrium cannot have error below the Boltzmann value set by the binding free-energy difference; any proofreading that does better must dissipate free energy, and the achievable error decreases with the dissipation.

Let a template-directed copying process choose between a correct monomer and an incorrect monomer present at equal concentrations, whose binding free energies differ by $\Delta>0$, and let $\eta$ be the stationary fraction of incorrect monomers incorporated. Let $\beta=1/(k_BT)$ and let $D\ge0$ be the free energy dissipated per incorporated monomer.

**Theorem (Bennett, 1979).** Under the hypotheses above, if the process operates at equilibrium ($D=0$), then the error equals the Boltzmann value below, and any copying scheme with error $\eta<\eta_{\mathrm{eq}}$ dissipates $D>0$; with proofreading cycles driven by an external chemical potential, the error can be lowered towards $\eta_{\mathrm{eq}}^2$ and beyond, with dissipation per monomer increasing as $\eta$ decreases, according to the source's dissipation-error relation:

$$
D=0\ \implies\ \eta=\eta_{\mathrm{eq}}=\frac{e^{-\beta\Delta}}{1+e^{-\beta\Delta}},\qquad \eta<\eta_{\mathrm{eq}}\ \implies\ D>0 .
$$

The equilibrium bound is a consequence of detailed balance: at equilibrium the relative abundances of correct and incorrect incorporations follow their Boltzmann weights, whatever the kinetic pathway.

## Depends on

None.

## Proof depends on

- [No proofreading at equilibrium](../../../../Biology/not-yet-classified/kinetic-proofreading/le-error-fraction-of-equilibrium.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Thermodynamic model of copying with correct and incorrect monomers and its entropy production.
2. Equilibrium error from Boltzmann statistics and detailed balance.
3. Proofreading cycles driven by an external chemical potential and their error.
4. Dissipation-error relation and its limits.

## Sources

- [C. H. Bennett, *Dissipation-error tradeoff in proofreading*, BioSystems 11(2-3) (1979), 85-91.](https://doi.org/10.1016/0303-2647(79)90003-0)
