# Wilson–Cowan subsystem has the same fixed points

Wilson and Cowan's model is recovered from the three-state mean-field system of neural populations by fixing each refractory fraction at its equilibrium value. This page compares the fixed points of the full system with the fixed points of the resulting Wilson–Cowan subsystem.

Neurons are sensitive, active or refractory. The network is split into $n$ populations. In population $J$ a sensitive neuron activates at rate $\alpha_JF_J(B_J)$, an active one becomes refractory at rate $\beta_J$, and a refractory one becomes sensitive at rate $\gamma_J$. Here $\alpha_J,\beta_J,\gamma_J>0$, $F_J\ge 0$ is an increasing response function and $B_J=\sum_K c_{JK}A_K+Q_J$ is the input, with $c_{JK}=|K|W_{JK}$. In this input, $|K|$ is the number of neurons of population $K$, $W_{JK}$ is the weight of the connection from a neuron of $K$ to a neuron of $J$, and $Q_J$ is the input to $J$ from outside the network. With the mean-field closure (covariances neglected), the active, refractory and sensitive fractions $A_J,R_J,S_J=1-A_J-R_J$ satisfy the full system

$$\dot A_J=-\beta_JA_J+\alpha_JF_J(B_J)S_J,\qquad \dot R_J=-\gamma_JR_J+\beta_JA_J,\qquad \dot S_J=-\alpha_JF_J(B_J)S_J+\gamma_JR_J,$$

a $2n$-dimensional system on $\mathcal D_n=\{(A_J,R_J)_J: A_J,R_J\ge 0,\ A_J+R_J\le 1\}$.

Fixing each refractory fraction at its equilibrium value $R_J=\frac{\beta_J}{\gamma_J}A_J$ gives the $n$-dimensional subsystem

$$\dot A_J=-\beta_JA_J+\alpha_JF_J(B_J)\Bigl(1-\bigl(1+\tfrac{\beta_J}{\gamma_J}\bigr)A_J\Bigr),$$

which is Wilson and Cowan's equation with time constant $\tau_J=1/\beta_J$, refractory period $r_J=1/\beta_J+1/\gamma_J$, response function $f_J=\alpha_JF_J$ and coupling coefficients $w_{JK}=c_{JK}/\beta_K$, written for the firing rate $\beta_JA_J$. Below, the two systems are the full system and this Wilson–Cowan subsystem, and a point $(A_J)_J$ of the subsystem is identified with the point $(A_J,\frac{\beta_J}{\gamma_J}A_J)_J$ of $\mathcal D_n$.

**Proposition.** Both systems have the same fixed points.

## Sources

- V. Painchaud, N. Doyon, P. Desrosiers, "Beyond Wilson–Cowan dynamics: oscillations and chaos without inhibition", Biological Cybernetics 116(5–6) (2022) 527–543, <https://doi.org/10.1007/s00422-022-00941-w>, PMCID PMC9691500. Sect. 3 (Relationship with the Wilson–Cowan model), Eq. (11) and the discussion after the Corollary to Proposition 2.
