# Homogeneous SIS fit overestimates SIS-NCD R0

This page compares a risk-structured SIS model, in which a non-communicable disease splits the susceptibles into healthy and weakened classes, with a homogeneous SIS model fitted to the same population without the non-communicable dynamics. It asks how the two basic reproduction numbers relate.

Healthy susceptibles $S$ develop a non-communicable condition at rate $a$ and become weakened susceptibles $W$; they return at rate $b$. Both groups catch an SIS infection with different transmission coefficients $\beta_S$ and $\beta_W$. Infecteds $I$ recover into $S$ at rate $\gamma_S$ or into $W$ at rate $\gamma_W$ per infected:

$$
S'=-aS+bW-\beta_SSI+\gamma_SI,\qquad W'=aS-bW-\beta_WWI+\gamma_WI,\qquad I'=\beta_SSI+\beta_WWI-\gamma I,
$$

with $\gamma=\gamma_S+\gamma_W$, constant total population $N=S+W+I$, and all parameters $a,b,\beta_S,\beta_W,\gamma_S,\gamma_W$ positive. The basic reproduction number of this model is

$$
R_0=\frac{b\beta_S+a\beta_W}{(a+b)(\gamma_S+\gamma_W)}\,N .
$$

The homogeneous SIS fit ignores the weakened class. It treats the non-communicable disease as already at its equilibrium, where a fraction $b/(a+b)$ of the population is free of it and a fraction $a/(a+b)$ is not. It then uses the averaged transmission and recovery coefficients

$$
\hat\beta=\beta_S\frac{b}{a+b}+\beta_W\frac{a}{a+b},\qquad \hat\gamma=\gamma_S\frac{b}{a+b}+\gamma_W\frac{a}{a+b}
$$

in the homogeneous SIS model $S'=-\hat\beta SI+\hat\gamma I$, $I'=\hat\beta SI-\hat\gamma I$. That model's basic reproduction number is

$$
\widehat R_0=\frac{\hat\beta}{\hat\gamma}N=\frac{b\beta_S+a\beta_W}{b\gamma_S+a\gamma_W}\,N .
$$

**Theorem.** Ignoring the non-communicable dynamics and fitting a homogeneous SIS model overestimates the reproduction number: $\widehat R_0>R_0$.

## Related topics

- [SIS epidemic model](../../../sir-seir-and-sis-models/sis-epidemic-model/README.md)

## Sources

- M. Marvá, E. Venturino and M.C. Vera, "A Minimal Model Coupling Communicable and Non-Communicable Diseases", *Mathematical Modelling of Natural Phenomena* 18 (2023), 23, <https://doi.org/10.1051/mmnp/2023026>. Preprint version: arXiv:2303.15928 (2023), Section 4.2, <https://doi.org/10.48550/arXiv.2303.15928>.
