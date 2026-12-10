# Oscillations of one excitatory population

The Wilson–Cowan model needs inhibition to oscillate. For a single neural population with an explicit refractory state, the mean-field system is planar. This page asks whether such a single population, with only excitatory self-coupling, can have oscillating activity.

Neurons are sensitive, active or refractory. Take a single population and drop the population subscripts. A sensitive neuron activates at rate $\alpha F(B)$, an active one becomes refractory at rate $\beta$, and a refractory one becomes sensitive at rate $\gamma$. Here $\alpha,\beta,\gamma>0$ and $F\ge 0$ is an increasing response function. The input is $B=cA+Q$, where $Q$ is an external input. The self-coupling $c=|J|W$ is the number $|J|$ of neurons in the population times the weight $W$ of the connections between them. The population is excitatory when $c>0$. With the mean-field closure (covariances neglected), the active and refractory fractions $A,R$ satisfy

$$\dot A=-\beta A+\alpha F(cA+Q)(1-A-R),\qquad \dot R=-\gamma R+\beta A,$$

on $\mathcal D_1=\{(A,R): A,R\ge 0,\ A+R\le 1\}$.

**Proposition.** For suitable parameters with $c>0$, a single excitatory population can oscillate: the system has a periodic orbit (a limit cycle) in $\mathcal D_1$.

## Expansion

The extra refractory dimension is what lets an excitatory population oscillate.

## Sources

- V. Painchaud, N. Doyon, P. Desrosiers, "Beyond Wilson–Cowan dynamics: oscillations and chaos without inhibition", Biological Cybernetics 116(5–6) (2022) 527–543, <https://doi.org/10.1007/s00422-022-00941-w>, PMCID PMC9691500. Sect. 4.1 (numerical example with parameters (15)) and Appendix B (region B of Fig. 15, where the single fixed point is unstable and the Poincaré–Bendixson theorem gives a limit cycle).
