# No cycles for one refractory population

For a single neural population with an explicit refractory state, the mean-field system is planar. This page gives a condition on the transition rates and the self-coupling under which oscillations are impossible.

Neurons are sensitive, active or refractory. Take a single population and drop the population subscripts. A sensitive neuron activates at rate $\alpha F(B)$, an active one becomes refractory at rate $\beta$, and a refractory one becomes sensitive at rate $\gamma$. Here $\alpha,\beta,\gamma>0$, $F\ge 0$ is an increasing, differentiable response function with derivative $F'$, and $\sup F'$ is the supremum of $F'$. The input is $B=cA+Q$, where $Q$ is an external input. The self-coupling $c=|J|W$ is the number $|J|$ of neurons in the population times the weight $W$ of the connections between them. The population is excitatory when $c>0$ and inhibitory when $c<0$. With the mean-field closure (covariances neglected), the active and refractory fractions $A,R$ satisfy

$$\dot A=-\beta A+\alpha F(cA+Q)(1-A-R),\qquad \dot R=-\gamma R+\beta A,$$

on $\mathcal D_1=\{(A,R): A,R\ge 0,\ A+R\le 1\}$.

**Proposition.** For one population with self-coupling $c$, if $\beta+\gamma>\alpha c\sup F'$ the system has no periodic orbits in $\mathcal D_1$; in particular a single inhibitory population ($c<0$) never oscillates.

## Expansion

The divergence of the planar field is $-\beta-\gamma-\alpha F+\alpha c(1-A-R)F'\le-\beta-\gamma+\alpha\max(c,0)\sup F'<0$ (for $c < 0$ the hypothesis holds automatically when $\sup F' < \infty$), and Bendixson's criterion excludes cycles.

## Sources

- V. Painchaud, N. Doyon, P. Desrosiers, "Beyond Wilson–Cowan dynamics: oscillations and chaos without inhibition", Biological Cybernetics 116(5–6) (2022) 527–543, <https://doi.org/10.1007/s00422-022-00941-w>, PMCID PMC9691500. Proposition 3 and the remark after it.
