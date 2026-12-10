# Well-posedness of the fractional SEIPAHRF model

This page concerns a Caputo fractional-order COVID-19 model with eight compartments, including super-spreaders. It asks whether the model is mathematically and biologically well posed: whether solutions exist, whether they are unique, and whether they stay in a biologically meaningful region.

**Model.** For $0<\alpha<1$ let ${}^{C}D^{\alpha}$ be the Caputo derivative ${}^{C}D^{\alpha}x(t)=\frac{1}{\Gamma(1-\alpha)}\int_0^t (t-s)^{-\alpha}x'(s)\,ds$, where $\Gamma$ is the Euler Gamma function. A population of constant size $N=S+E+I+P+A+H+R+F$ is split into susceptible $S$, exposed $E$, symptomatic infectious $I$, super-spreaders $P$, asymptomatic $A$, hospitalized $H$, recovered $R$ and dead $F$:

$$
\begin{aligned}
{}^{C}D^{\alpha}S&=-\tfrac{S}{N}\bigl(\beta I+l\beta H+\beta'P\bigr), & {}^{C}D^{\alpha}E&=\tfrac{S}{N}\bigl(\beta I+l\beta H+\beta'P\bigr)-\kappa E,\\
{}^{C}D^{\alpha}I&=\kappa\rho_1E-\varpi_iI, & {}^{C}D^{\alpha}P&=\kappa\rho_2E-\varpi_pP,\\
{}^{C}D^{\alpha}A&=\kappa(1-\rho_1-\rho_2)E, & {}^{C}D^{\alpha}H&=\gamma_a(I+P)-\varpi_hH,\\
{}^{C}D^{\alpha}R&=\gamma_i(I+P)+\gamma_rH, & {}^{C}D^{\alpha}F&=\delta_iI+\delta_pP+\delta_hH,
\end{aligned}
$$

with $\varpi_i=\gamma_a+\gamma_i+\delta_i$, $\varpi_p=\gamma_a+\gamma_i+\delta_p$, $\varpi_h=\gamma_r+\delta_h$, transmission rates $\beta$ (symptomatic), $l\beta$ (hospitalized) and $\beta'$ (super-spreaders), and fractions $\rho_1,\rho_2$ of exposed becoming symptomatic and super-spreaders. Here $l$ is the relative transmissibility of hospitalized patients, $\kappa$ is the rate at which exposed individuals become infectious, $\gamma_a$ is the rate at which symptomatic individuals and super-spreaders are hospitalized, $\gamma_i$ is the recovery rate without hospitalization, $\gamma_r$ is the recovery rate of hospitalized patients, and $\delta_i,\delta_p,\delta_h$ are the disease-induced death rates of symptomatic individuals, super-spreaders and hospitalized patients. $\mathbb R^8_{+}$ denotes the set of vectors in $\mathbb R^8$ with nonnegative entries.

**Theorem (well-posedness).** For nonnegative initial data the system has a unique solution, and it stays in $\Omega=\{(S,E,I,P,A,H,R,F)\in\mathbb R^8_{+}: S+\dots+F\le N\}$.

## Expansion

Well-posedness follows from a linear-growth bound on the vector field (existence on $[0,\infty)$ for Caputo systems) and the generalized mean value theorem $x(t)=x(0)+\frac{1}{\Gamma(\alpha)}{}^{C}D^{\alpha}x(\eta)\,t^{\alpha}$, which shows that a component with nonnegative Caputo derivative on its boundary face cannot become negative.

## Sources

- F. Ndaïrou and D. F. M. Torres, "Mathematical analysis of a fractional COVID-19 model applied to Wuhan, Spain and Portugal", arXiv:2106.15407 (2021), Section 4, Theorem (existence and uniqueness of a non-negative solution), <https://doi.org/10.48550/arXiv.2106.15407>.
- Published version: F. Ndaïrou and D. F. M. Torres, "Mathematical Analysis of a Fractional COVID-19 Model Applied to Wuhan, Spain and Portugal", Axioms 10 (2021), 135, Section 4, Theorem (existence and uniqueness of a non-negative solution), <https://doi.org/10.3390/axioms10030135>.
