# Backward bifurcation in the SIS-NCD model

This page concerns a risk-structured SIS epidemic model in which a non-communicable disease splits the susceptibles into healthy and weakened classes. It asks in which direction the endemic equilibria branch off the communicable-disease-free equilibrium as the basic reproduction number $R_0$ crosses 1.

Healthy susceptibles $S$ develop a non-communicable condition at rate $a$ and become weakened susceptibles $W$; they return at rate $b$. Both groups catch an SIS infection with different transmission coefficients $\beta_S$ and $\beta_W$. Infecteds $I$ recover into $S$ at rate $\gamma_S$ or into $W$ at rate $\gamma_W$ per infected:

$$
S'=-aS+bW-\beta_SSI+\gamma_SI,\qquad W'=aS-bW-\beta_WWI+\gamma_WI,\qquad I'=\beta_SSI+\beta_WWI-\gamma I,
$$

with $\gamma=\gamma_S+\gamma_W$ and constant total population $N=S+W+I$. The communicable-disease-free equilibrium is

$$
E_0^*=\Big(\frac{b}{a+b}N,\ \frac{a}{a+b}N,\ 0\Big),
$$

and the basic reproduction number is

$$
R_0=\frac{b\beta_S+a\beta_W}{(a+b)(\gamma_S+\gamma_W)}\,N .
$$

An endemic equilibrium is an equilibrium of the system with $I>0$. The endemic equilibria branch off $E_0^*$ at $R_0=1$. This bifurcation is supercritical (forward) when endemic equilibria near $E_0^*$ exist only for $R_0>1$, and subcritical (backward) when the branch of endemic equilibria extends to values $R_0<1$. In the homogeneous SIS model, with one susceptible class $S$, transmission coefficient $\beta_S$ and recovery rate $\gamma_S$, the corresponding reproduction number is $R_{0,S}=\beta_SN/\gamma_S$.

**Theorem.** Unlike in the homogeneous SIS model, the risk structure created by the non-communicable disease can make the bifurcation at $R_0=1$ subcritical (backward). Endemic equilibria can then exist for $R_0<1$.

## Proof sketch

Backward bifurcation arises because recovery redistributes individuals between the $S$ and $W$ classes in proportions $\gamma_S:\gamma_W$ that differ from the disease-free split $b:a$.

## Related topics

- [SIS epidemic model](../../../sir-seir-and-sis-models/sis-epidemic-model/README.md)

## Sources

- M. Marvá, E. Venturino and M.C. Vera, "A Minimal Model Coupling Communicable and Non-Communicable Diseases", *Mathematical Modelling of Natural Phenomena* 18 (2023), 23, <https://doi.org/10.1051/mmnp/2023026>. Preprint version: arXiv:2303.15928 (2023), Section 3 (bifurcation analysis) and Section 4.1, <https://doi.org/10.48550/arXiv.2303.15928>.
