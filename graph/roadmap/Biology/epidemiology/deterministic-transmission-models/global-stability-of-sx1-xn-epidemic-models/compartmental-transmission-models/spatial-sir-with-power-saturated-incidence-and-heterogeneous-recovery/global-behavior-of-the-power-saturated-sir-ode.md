# Global behavior of the power-saturated SIR ODE

This page is about the SIR epidemic model with no spatial structure, where incidence grows like a power of the number of infected individuals and saturates as that number grows. It asks how the susceptible and infected populations behave over all time, and what decides whether infections rise first.

**ODE model.** Let $S(t)$ and $I(t)$ be the numbers of susceptible and infected individuals at time $t \ge 0$. Let $\tau,\kappa,\lambda,p,q > 0$ with $1 \le p \le q + 1$ and $S_0, I_0 > 0$. Here $\tau$, $\kappa$, $p$ and $q$ are transmission parameters: $\tau I^p$ measures the force of infectiousness, and $1/(1+\kappa I^q)$ measures the drop in infectiousness from behavioral change. $\lambda$ is the removal rate of infected individuals. Consider the system

$$S' = -\frac{\tau I^p}{1 + \kappa I^q}\,S, \qquad I' = \frac{\tau I^p}{1 + \kappa I^q}\,S - \lambda I, \qquad S(0) = S_0,\ I(0) = I_0,$$

and let

$$R_0 = \frac{\tau I_0^{p-1} S_0}{\lambda(1 + \kappa I_0^q)}.$$

The constraint $p \le q + 1$ keeps the incidence per infective $\tau I^{p-1}S/(1+\kappa I^q)$ bounded in $I$.

**Theorem.** The system has a unique global solution with $S, I \ge 0$, and if $R_0 < 1$ then $S$ decreases to $S_\infty > 0$ and $I$ decreases to $0$; if $R_0 > 1$ then $S$ decreases to $S_\infty > 0$ while $I$ first increases and then decreases to $0$. Here $S_\infty = \lim_{t\to\infty} S(t)$.

## Depends on

- [Solution of the Kermack–McKendrick SIR system](../../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)

## Proof depends on

None.

## Sources

- Pierre Magal, Glenn F. Webb, Yixiang Wu, "Spatial spread of epidemic diseases in geographical settings: Seasonal influenza epidemics in Puerto Rico", Discrete and Continuous Dynamical Systems - B 25 (2020), 2185–2202, <https://doi.org/10.3934/dcdsb.2019223>. Published version of arXiv:1801.01856, cited next; locators there refer to the arXiv version.
- Pierre Magal, Glenn F. Webb, Yixiang Wu, "Spatial Spread of Epidemic Diseases in Geographical Settings: Seasonal Influenza Epidemics in Puerto Rico", arXiv (2018). Theorem 4.1 (Appendix). <https://doi.org/10.48550/arXiv.1801.01856>
