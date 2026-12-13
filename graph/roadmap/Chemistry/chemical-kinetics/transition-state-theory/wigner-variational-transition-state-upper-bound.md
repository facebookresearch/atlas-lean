# Wigner's variational transition-state theory upper bound

For classical dynamics in thermal equilibrium, the one-way flux through any dividing surface between reactants and products bounds the exact reaction rate from above, with equality exactly when no trajectory recrosses the surface; minimizing over surfaces gives the variational rate.

Let $\Omega\subset\mathbb R^f$ be open (nuclear configurations), $\Gamma=\Omega\times\mathbb R^f$ the phase space with coordinates $(q,p)$, and $H\in C^2(\Gamma)$ a Hamiltonian, for example $H=\frac12p^{\mathsf T}M^{-1}p+V(q)$ with a potential energy surface $V$. Assume the Hamiltonian flow $\phi_t$ is complete and $R,P\subset\Omega$ are disjoint closed sets (reactant and product regions) with reactant partition function $Q_R=\int_{R\times\mathbb R^f}e^{-\beta H}\,dq\,dp\in(0,\infty)$ at inverse temperature $\beta>0$. A dividing surface is $S=\{q\in\Omega:s(q)=0\}$ for some $s\in C^1(\Omega)$ with $s<0$ on $R$, $s>0$ on $P$ and $\nabla s\ne0$ on $S$; along trajectories $\dot s=\nabla s(q)\cdot\partial_pH(q,p)$. A reactive segment is a piece of trajectory that leaves $R$ and next enters $P$ without returning to $R$. Define

$$k_{\mathrm{TST}}(S)=\frac1{Q_R}\int_\Gamma\delta(s(q))\,\big(\dot s\big)_+\,e^{-\beta H(q,p)}\,dq\,dp,$$

the canonical one-way flux through $S$ from the reactant side, where $\delta(s(q))\,dq$ denotes the measure $|\nabla s|^{-1}d\sigma$ with $d\sigma$ the surface measure on $S$, and let $k_{\mathrm{exact}}$ be the flux of reactive segments, $1/Q_R$ times the number of reactive segments per unit time in the stationary measure $e^{-\beta H}dq\,dp$, which does not depend on $S$. Each reactive segment crosses $S$ in the positive direction at least once, so

$$k_{\mathrm{exact}}\le k_{\mathrm{TST}}(S)\quad\text{for every dividing surface }S,\qquad k_{\mathrm{exact}}\le\inf_Sk_{\mathrm{TST}}(S).$$

Equality $k_{\mathrm{exact}}=k_{\mathrm{TST}}(S)$ holds (when both are finite) if and only if, for almost every phase point $z\in S\times\mathbb R^f$ with $\dot s(z)>0$ with respect to the flux measure, the trajectory through $z$ was in $R$ at some time before reaching $z$ and is in $P$ at some time after it, and on the segment between its last exit from $R$ before $z$ and its first entry into $P$ after $z$ it meets $S$ only at $z$: there is no recrossing within the reactive segment. Nothing is assumed about the trajectory before that exit from $R$ or after that entry into $P$.

## Context

Graduate chemical kinetics. Wigner's insight turned transition-state theory into a variational principle: the best dividing surface minimizes the one-way flux, the basis of canonical variational transition-state theory. The bound is classical; quantum tunnelling and zero-point effects are outside it, and identifying $k_{\mathrm{exact}}$ with a phenomenological rate constant requires a separation of time scales between barrier crossing and equilibration within reactants. The potential $V$ in the example Hamiltonian is typically a [Born–Oppenheimer potential energy surface](../../quantum-chemistry-and-spectroscopy/molecular-hamiltonian-and-born-oppenheimer/born-oppenheimer-potential-energy-surface.md), but the bound holds for any $C^2$ Hamiltonian with complete flow.

## Depends on

None.

## Proof depends on

None.

## Informally uses

- [Liouville's theorem for Hamiltonian flows](../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md)

## Expansion

The measure $\mu=e^{-\beta H}dq\,dp$ is invariant under $\phi_t$ by Liouville's theorem and conservation of $H$. Its flux measure on $S\times\mathbb R^f$, with density $\delta(s)\,(\dot s)_+$ for positive crossings, counts positive crossings of $S$ per unit time (a standard flux-counting formula for invariant measures). Along a reactive segment $s$ passes from negative to positive values, so it has at least one positive crossing; assigning each segment its first positive crossing defines an injection from reactive segments into positive crossings, giving the inequality. The difference $k_{\mathrm{TST}}(S)-k_{\mathrm{exact}}$ is the flux of positive crossings that are not first crossings of a reactive segment, which vanishes iff almost every positive crossing belongs to a reactive segment crossing $S$ exactly once. A good expansion adds pages for the flux (Kac-type) counting formula for transversal sections of measure-preserving flows, and measurable selection of first crossings.

## Sources

- E. Wigner, *Calculation of the Rate of Elementary Association Reactions*, The Journal of Chemical Physics 5 (9) (1937) 720–725, <https://doi.org/10.1063/1.1750107>.
- James C. Keck, *Variational Theory of Reaction Rates*, in I. Prigogine (ed.), Advances in Chemical Physics, vol. 13, Wiley, 1967, pp. 85–121, <https://doi.org/10.1002/9780470140154.ch5>.
