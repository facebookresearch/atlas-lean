# Params

Parameters of the two-variant SIRS model: the recruitment rate $\Lambda$ (`lambda`), the
death rates $d_S$, $d_{I_i}$ and $d_R$ (`dS`, `dI i`, `dR`), the transmission rates $\beta_i$
(`beta i`), recovery rates $\gamma_i$ (`gamma i`), detection rates $\rho_i$ (`rho i`) and the
waning rate $\delta$ (`delta`), for the variants $i = 1, 2$. The two variants are indexed by
`Fin 2`, with index `0` representing variant 1. The structure imposes no sign constraints.
