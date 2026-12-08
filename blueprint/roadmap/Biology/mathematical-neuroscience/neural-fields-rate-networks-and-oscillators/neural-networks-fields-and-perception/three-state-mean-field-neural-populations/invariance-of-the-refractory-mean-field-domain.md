# Invariance of the refractory mean-field domain

This page sets up the three-state mean-field model of neural populations, in which the active and refractory fractions of each population are dynamical variables. It asks whether the dynamics preserve the domain where these fractions make sense as proportions of neurons.

Neurons are sensitive, active or refractory. The network is split into $n$ populations. In population $J$ a sensitive neuron activates at rate $\alpha_JF_J(B_J)$, an active one becomes refractory at rate $\beta_J$, and a refractory one becomes sensitive at rate $\gamma_J$. Here $\alpha_J,\beta_J,\gamma_J>0$, $F_J\ge 0$ is an increasing response function and $B_J=\sum_K c_{JK}A_K+Q_J$ is the input, with $c_{JK}=|K|W_{JK}$. In this input, $|K|$ is the number of neurons of population $K$, and $W_{JK}$ is the weight of the connection from a neuron of $K$ to a neuron of $J$ (positive when $K$ is excitatory, negative when it is inhibitory). $Q_J$ is the input to $J$ from outside the network. With the mean-field closure (covariances neglected), the active, refractory and sensitive fractions $A_J,R_J,S_J=1-A_J-R_J$ satisfy

$$\dot A_J=-\beta_JA_J+\alpha_JF_J(B_J)S_J,\qquad \dot R_J=-\gamma_JR_J+\beta_JA_J,\qquad \dot S_J=-\alpha_JF_J(B_J)S_J+\gamma_JR_J,$$

a $2n$-dimensional system on $\mathcal D_n=\{(A_J,R_J)_J: A_J,R_J\ge 0,\ A_J+R_J\le 1\}$.

**Proposition.** $\mathcal D_n$ is invariant under the flow of this system.

## Expansion

On a boundary face where some fraction vanishes, its derivative is a sum of nonnegative terms, so the field points into $\mathcal D_n$.

## Sources

- V. Painchaud, N. Doyon, P. Desrosiers, "Beyond Wilson–Cowan dynamics: oscillations and chaos without inhibition", Biological Cybernetics 116(5–6) (2022) 527–543, <https://doi.org/10.1007/s00422-022-00941-w>, PMCID PMC9691500. Proposition 1.
