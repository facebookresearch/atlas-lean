# Global threshold of the homogeneous SIS model

This page concerns the homogeneous SIS model with density-dependent transmission, the single-susceptible-class special case of the risk-structured SIS model with a non-communicable disease state. It asks how the model's basic reproduction number decides its long-term behaviour.

Susceptibles $S$ catch the infection with transmission coefficient $\beta_S>0$, and infecteds $I$ recover back into $S$ at rate $\gamma_S>0$:

$$
S'=-\beta_SSI+\gamma_SI,\qquad I'=\beta_SSI-\gamma_SI,
$$

with constant total population $N=S+I>0$. The state space is $\{(S,I):\ S\ge 0,\ I\ge 0,\ S+I=N\}$. The model has the disease-free equilibrium $(S^*,I^*)=(N,0)$ and the endemic equilibrium $(S^*,I^*)=(\gamma_S/\beta_S,\ N-\gamma_S/\beta_S)$. Its basic reproduction number is $R_{0,S}=\beta_SN/\gamma_S$.

**Theorem.** In the homogeneous SIS model, $R_{0,S}=\beta_SN/\gamma_S$ is a sharp global threshold: if $R_{0,S}<1$, every solution in the state space converges to the disease-free equilibrium $(N,0)$; if $R_{0,S}>1$, every solution in the state space with $I(0)>0$ converges to the endemic equilibrium $(\gamma_S/\beta_S,\ N-\gamma_S/\beta_S)$.

## Related topics

- [SIS epidemic model](../../../sir-seir-and-sis-models/sis-epidemic-model/README.md)

## Sources

- M. Marvá, E. Venturino and M.C. Vera, "A Minimal Model Coupling Communicable and Non-Communicable Diseases", *Mathematical Modelling of Natural Phenomena* 18 (2023), 23, <https://doi.org/10.1051/mmnp/2023026>. Preprint version: arXiv:2303.15928 (2023), Section 2 (SIS model paragraph), <https://doi.org/10.48550/arXiv.2303.15928>.
