# Boundedness and positivity of the SIS-NCD model

This page concerns the well-posedness of a risk-structured SIS epidemic model, the SIS-NCD model, in which a non-communicable disease splits the susceptibles into healthy and weakened classes. It asks whether solutions that start with non-negative compartment sizes keep them non-negative and bounded.

Healthy susceptibles $S$ develop a non-communicable condition at rate $a$ and become weakened susceptibles $W$; they return at rate $b$. Both groups catch an SIS infection with different transmission coefficients $\beta_S$ and $\beta_W$. Infecteds $I$ recover into $S$ at rate $\gamma_S$ or into $W$ at rate $\gamma_W$ per infected:

$$
S'=-aS+bW-\beta_SSI+\gamma_SI,\qquad W'=aS-bW-\beta_WWI+\gamma_WI,\qquad I'=\beta_SSI+\beta_WWI-\gamma I,
$$

with $\gamma=\gamma_S+\gamma_W$. Since $S'+W'+I'=0$, the total population $N=S+W+I$ is constant along solutions, so $N=S(0)+W(0)+I(0)$. The non-negative cone is $\bar{\mathbb R}_+^3=\{(S,W,I)\in\mathbb R^3:\ S\ge 0,\ W\ge 0,\ I\ge 0\}$.

**Proposition.** Let the parameters $a,b,\beta_S,\beta_W,\gamma_S,\gamma_W$ be non-negative. Solutions are bounded and the non-negative cone is forward invariant: every solution with initial data $(S(0),W(0),I(0))\in\bar{\mathbb R}_+^3$ exists for all $t\ge 0$, stays in $\bar{\mathbb R}_+^3$, and satisfies $0\le S(t),\,W(t),\,I(t)\le N$ for all $t\ge 0$.

## Sources

- M. Marvá, E. Venturino and M.C. Vera, "A Minimal Model Coupling Communicable and Non-Communicable Diseases", *Mathematical Modelling of Natural Phenomena* 18 (2023), 23, <https://doi.org/10.1051/mmnp/2023026>. Preprint version: arXiv:2303.15928 (2023), Proposition 1 (Section 3), <https://doi.org/10.48550/arXiv.2303.15928>.
