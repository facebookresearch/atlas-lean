# Accumulant criterion and morphological escape transition to unfrustrated bulk

In open-boundary frustrated assembly with saturating excess energy $\epsilon_{\mathrm{ex}}(W) \to \epsilon_\infty$, finite aggregates are stable relative to bulk iff the bulk surplus $\Delta\epsilon(W^*) = (\partial A/\partial W)_\Sigma > 0$; when $\epsilon_\infty - \epsilon_{\mathrm{ex}}(W) \sim W^{-\nu}$ with $\nu > 1$, self-limitation ends at a maximal escape size $W_{\max}$ via a first-order transition.

**Theorem (Hagan–Grason accumulant criterion; Grason soft-frustration threshold).** Consider the open-boundary per-subunit energy $\epsilon(W) = -\epsilon_0 + \Sigma/W + \epsilon_{\mathrm{ex}}(W)$ ($\Sigma > 0$) with monotonically increasing excess energy saturating to $\epsilon_{\mathrm{ex}}(W \to \infty) = \epsilon_\infty \in (0, \infty)$, so the bulk state has energy $\epsilon(W \to \infty) = -\epsilon_0 + \epsilon_\infty$.

**1. (Bulk energy surplus and accumulant criterion.)** At an equilibrium finite width $W^* > 0$ solving $\Sigma = (W^*)^2 \epsilon_{\mathrm{ex}}'(W^*)$, define the **bulk energy surplus** $\Delta\epsilon(W^*) \equiv \epsilon(W \to \infty) - \epsilon(W^*)$ and the **accumulant** $A(W) \equiv W[\epsilon(W \to \infty) - \epsilon(W)] = W[\epsilon_\infty - \epsilon_{\mathrm{ex}}(W)] - \Sigma$. Then (Hagan and Grason 2021, Section III.B.1, Eqs. (47)–(51))

$$
\Delta\epsilon(W^*) = \frac{\partial}{\partial W^*}\Bigl(W^*\bigl[\epsilon_\infty - \epsilon_{\mathrm{ex}}(W^*)\bigr]\Bigr) = \left(\frac{\partial A}{\partial W}\right)_\Sigma\Big|_{W = W^*}.
$$

Finite aggregates are thermodynamically stable relative to unlimited bulk if and only if $\Delta\epsilon(W^*) > 0$ (equivalently $(\partial A/\partial W)_\Sigma > 0$).

**2. (First-order escape size $W_{\max}$ versus continuous limit.)** Suppose the residual excess energy decays as $\epsilon_\infty - \epsilon_{\mathrm{ex}}(W) \sim W^{-\nu}$ as $W \to \infty$. When $\nu > 1$, $A(W)$ decreases at large $W$, so the range of equilibrium self-limiting widths terminates at a finite maximal escape size $W_{\max}$ and maximal surface energy $\Sigma_{\max}$ (satisfying $A(W_{\max}) = 0$, i.e., $\Sigma_{\max} = W_{\max}[\epsilon_\infty - \epsilon_{\mathrm{ex}}(W_{\max})]$), where a first-order discontinuous transition to unlimited bulk occurs. When $0 < \nu < 1$, $A(W)$ increases for all large $W$ and self-limiting equilibria extend continuously to $W^* \to \infty$ as $\Sigma \to \infty$ (Hagan and Grason 2021, Section III.B.1).

**3. (Critical frustration strength for self-limiting regimes.)** When the bulk escape energy is tied to the preferred misfit ($\epsilon_\infty = \frac{1}{2} C s_0^2$), a self-limiting equilibrium regime exists between dispersed monomers and flattened bulk only above a critical frustration strength (e.g., $K_0 > K_c$ in curved crystalline caps, Grason 2016, Section II.B.2; above a critical $f_0$ in Hagan and Grason 2021, Section III.B.3); for weak frustration ($K_0 < K_c$), finite domains are preempted by flattened macroscopic bulk.

## Depends on

- [Open-boundary self-limiting assembly energy and shape-relaxing frustration model](dimensional-crossover-1d-fibers-to-2d-ribbons-and-sheets.md)
- [Self-limiting equilibrium size equation of state and power-law scaling](general-power-law-self-limiting-size-scaling.md)

## Proof depends on

- [Open-boundary self-limiting assembly energy and shape-relaxing frustration model](dimensional-crossover-1d-fibers-to-2d-ribbons-and-sheets.md)
- [Self-limiting equilibrium size equation of state and power-law scaling](general-power-law-self-limiting-size-scaling.md)

## Sources

- M. F. Hagan and G. M. Grason, "Equilibrium mechanisms of self-limiting assembly", *Reviews of Modern Physics* 93 (2021), 025008, Section III.B.1 Eqs. (47)–(51) and Section III.B.3, [doi:10.1103/RevModPhys.93.025008](https://doi.org/10.1103/RevModPhys.93.025008).
- G. M. Grason, "Perspective: Geometrically frustrated assemblies", *The Journal of Chemical Physics* 145 (2016), 110901, Section II.B.2, [doi:10.1063/1.4962629](https://doi.org/10.1063/1.4962629).
