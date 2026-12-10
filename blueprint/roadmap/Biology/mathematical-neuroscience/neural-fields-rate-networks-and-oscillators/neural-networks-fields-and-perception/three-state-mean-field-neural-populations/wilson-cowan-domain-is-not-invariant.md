# Wilson–Cowan domain is not invariant

The Wilson–Cowan subsystem of the three-state mean-field model lives on the set where each refractory fraction is proportional to its active fraction. This page asks whether the full mean-field flow keeps that set, and so whether the reduction to Wilson–Cowan is dynamically stable.

Neurons are sensitive, active or refractory. The network is split into $n$ populations. In population $J$ a sensitive neuron activates at rate $\alpha_JF_J(B_J)$, an active one becomes refractory at rate $\beta_J$, and a refractory one becomes sensitive at rate $\gamma_J$. Here $\alpha_J,\beta_J,\gamma_J>0$, $F_J\ge 0$ is an increasing response function and $B_J=\sum_K c_{JK}A_K+Q_J$ is the input, with $c_{JK}=|K|W_{JK}$. In this input, $|K|$ is the number of neurons of population $K$, $W_{JK}$ is the weight of the connection from a neuron of $K$ to a neuron of $J$, and $Q_J$ is the input to $J$ from outside the network. With the mean-field closure (covariances neglected), the active, refractory and sensitive fractions $A_J,R_J,S_J=1-A_J-R_J$ satisfy the full system

$$\dot A_J=-\beta_JA_J+\alpha_JF_J(B_J)S_J,\qquad \dot R_J=-\gamma_JR_J+\beta_JA_J,\qquad \dot S_J=-\alpha_JF_J(B_J)S_J+\gamma_JR_J,$$

a $2n$-dimensional system on $\mathcal D_n=\{(A_J,R_J)_J: A_J,R_J\ge 0,\ A_J+R_J\le 1\}$. Its flow is the full flow.

Fixing each refractory fraction at its equilibrium value $R_J=\frac{\beta_J}{\gamma_J}A_J$ gives the $n$-dimensional Wilson–Cowan subsystem

$$\dot A_J=-\beta_JA_J+\alpha_JF_J(B_J)\Bigl(1-\bigl(1+\tfrac{\beta_J}{\gamma_J}\bigr)A_J\Bigr).$$

**Proposition.** The Wilson–Cowan domain $\mathcal D_n^{\mathrm{WC}}=\{R_J=\tfrac{\beta_J}{\gamma_J}A_J\ \forall J\}$ is not invariant under the full flow; hence it is not an attracting set and the Wilson–Cowan subsystem is not stable inside the full system.

## Expansion

At a point of $\mathcal D_n^{\mathrm{WC}}$ with $A_K=x$ chosen so that $\frac{\alpha_K\gamma_K}{\alpha_K\beta_K+\alpha_K\gamma_K+\beta_K\gamma_K}<x<\frac{\gamma_K}{\beta_K+\gamma_K}$ and $F_K$ suitably placed, the field has a nonzero component normal to the subspace, so it is not tangent.

## Sources

- V. Painchaud, N. Doyon, P. Desrosiers, "Beyond Wilson–Cowan dynamics: oscillations and chaos without inhibition", Biological Cybernetics 116(5–6) (2022) 527–543, <https://doi.org/10.1007/s00422-022-00941-w>, PMCID PMC9691500. Proposition 2 and its Corollary.
