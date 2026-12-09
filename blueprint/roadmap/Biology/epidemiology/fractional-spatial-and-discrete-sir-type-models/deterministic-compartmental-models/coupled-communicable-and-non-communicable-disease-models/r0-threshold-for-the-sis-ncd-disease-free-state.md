# R0 threshold for the SIS-NCD disease-free state

This page concerns a risk-structured SIS epidemic model in which a non-communicable disease splits the susceptibles into healthy and weakened classes. It asks when a small introduction of infection into the communicable-disease-free state dies out, measured by a basic reproduction number that combines both susceptible classes.

Healthy susceptibles $S$ develop a non-communicable condition at rate $a$ and become weakened susceptibles $W$; they return at rate $b$. Both groups catch an SIS infection with different transmission coefficients $\beta_S$ and $\beta_W$. Infecteds $I$ recover into $S$ at rate $\gamma_S$ or into $W$ at rate $\gamma_W$ per infected:

$$
S'=-aS+bW-\beta_SSI+\gamma_SI,\qquad W'=aS-bW-\beta_WWI+\gamma_WI,\qquad I'=\beta_SSI+\beta_WWI-\gamma I,
$$

with $\gamma=\gamma_S+\gamma_W$ and constant total population $N=S+W+I$. The communicable-disease-free equilibrium is

$$
E_0^*=(S_0^*,W_0^*,0)=\Big(\frac{b}{a+b}N,\ \frac{a}{a+b}N,\ 0\Big),
$$

and the basic reproduction number is

$$
R_0=\frac{b\beta_S+a\beta_W}{(a+b)(\gamma_S+\gamma_W)}\,N .
$$

**Proposition.** $E_0^*$ is locally asymptotically stable for $R_0<1$ and unstable for $R_0>1$.

## Proof sketch

At $I=0$ the $(S,W)$ subsystem is a two-state linear exchange with equilibrium $(bN,aN)/(a+b)$. Linearizing the $I$ equation there gives growth rate $\beta_SS_0^*+\beta_WW_0^*-\gamma$, which is negative exactly when $R_0<1$. The source states the two stability cases of its Proposition 2 in reversed order; the linearization above fixes the correct direction.

## Sources

- M. Marvá, E. Venturino and M.C. Vera, "A Minimal Model Coupling Communicable and Non-Communicable Diseases", *Mathematical Modelling of Natural Phenomena* 18 (2023), 23, <https://doi.org/10.1051/mmnp/2023026>. Preprint version: arXiv:2303.15928 (2023), Proposition 2 (Section 3), <https://doi.org/10.48550/arXiv.2303.15928>.
