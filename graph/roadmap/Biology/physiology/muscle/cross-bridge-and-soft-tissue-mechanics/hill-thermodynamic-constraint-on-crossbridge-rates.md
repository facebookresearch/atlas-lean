# T. L. Hill's thermodynamic constraint on cross-bridge rate functions

T. L. Hill showed that cross-bridge rates are constrained by thermodynamics: each forward/backward ratio equals the exponential of the free-energy drop plus the reservoir work of that step, so around a cycle hydrolysing one ATP the ratios multiply to $e^{A/k_BT}$.

Let $T>0$ and let a cross-bridge at position $x$ occupy states $1,\dots,m$ of a continuous-time Markov chain with rates $k_{ij}(x)\ge0$, $k_{ij}(x)>0$ iff $k_{ji}(x)>0$. Let $G_i(x)$ be basic free energies, $\mu_{ij}=-\mu_{ji}$ the chemical work of ligand reservoirs on the step $i\to j$, and $A\ge0$ the free energy of ATP hydrolysis, and assume that for every cycle $c$ the sum of $\mu_{ij}$ around $c$ equals $n_cA$, where $n_c$ is the net number of ATP hydrolysed around $c$.

**Theorem (Hill, 1974).** Under the hypotheses above, thermodynamic consistency requires, for every pair with $k_{ij}(x)>0$,

$$
\frac{k_{ij}(x)}{k_{ji}(x)}=\exp\Bigl(\frac{G_i(x)-G_j(x)+\mu_{ij}}{k_BT}\Bigr),
$$

so the product of $k_{ij}/k_{ji}$ around a cycle $c$ equals $e^{n_cA/(k_BT)}$ and steady-state entropy production is nonnegative. If $A=0$, every cycle product equals one, so at fixed $x$ the stationary distribution satisfies detailed balance and all net fluxes vanish.

## Depends on

None.

## Proof depends on

- [Kolmogorov's cycle theorem](../../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/kolmogorov-cycle-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Basic free energies of cross-bridge states and reservoir chemical work assigned to the ligand-exchanging steps
2. Detailed balance for every positive pair of rates at fixed position and the cycle products expressed through net ATP hydrolysis
3. Nonzero cycle affinity for positive A, and detailed balance with vanishing fluxes at A = 0 by Kolmogorov's criterion

## Sources

- [T. L. Hill, *Theoretical formalism for the sliding filament model of contraction of striated muscle. Part I*, Prog. Biophys. Mol. Biol. 28 (1974), 267-340](https://doi.org/10.1016/0079-6107(74)90020-0)
