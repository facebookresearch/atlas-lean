# Positivity and invariance in the SEIQRP model

This page concerns the fractional-order SEIQRP epidemic model with general incidence. It asks whether solutions that start with nonnegative class sizes keep them nonnegative, and whether the total population stays within a fixed bound for all later times.

**Model.** Let $D^\alpha$ be the Caputo derivative of order $\alpha \in (0,1]$. For $\alpha<1$ it is $D^\alpha x(t) = \frac{1}{\Gamma(1-\alpha)}\int_0^t (t-\xi)^{-\alpha}x'(\xi)\,d\xi$, and for $\alpha=1$ it is the ordinary derivative. The SEIQRP model has susceptible $S$, exposed $E$ (infectious during incubation), symptomatic infectious $I$, quarantined $Q$, recovered $R$ and protected (insusceptible) $P$ classes:

$$D^\alpha S = \Lambda - \beta_1 f_1(S)g_1(I) - \beta_2 f_2(S)g_2(E) - (\mu+\rho)S,$$

$$D^\alpha E = \beta_1 f_1(S)g_1(I) + \beta_2 f_2(S)g_2(E) - (\epsilon+\mu)E,$$

$$D^\alpha I = \epsilon E - (\delta+\mu)I,\qquad D^\alpha Q = \delta I - (\lambda+\kappa+\mu)Q,\qquad D^\alpha R = \lambda Q - \mu R,\qquad D^\alpha P = \rho S - \mu P .$$

Here $\Lambda$ is the inflow of susceptible individuals. $\beta_1$ and $\beta_2$ are the infection rates of the symptomatic infectious and of the exposed individuals. $\rho$ is the protection rate and $\epsilon$ is the incubation rate. $\delta$ is the rate at which symptomatic infections are diagnosed and quarantined. $\lambda$ and $\kappa$ are the cure rate and the disease death rate of quarantined individuals, and $\mu$ is the natural mortality rate.

The incidence functions satisfy $f_i(0) = g_i(0) = 0$; they are positive and strictly increasing for positive arguments; and $g_1'(I) \le g_1(I)/I$ and $g_2'(E)\le g_2(E)/E$ (concave-type incidence). The total population is $N = S+E+I+Q+R+P$.

**Theorem.** Solutions with nonnegative data stay nonnegative, and the set where the total population is at most $\Lambda/\mu$ is positively invariant.

## Sources

- C. Xu, Y. Yu, Y. Chen and Z. Lu, "Forecast analysis of the epidemics trend of COVID-19 in the United States by a generalized fractional-order SEIR model", arXiv:2004.12541 (2020), Section 3.1, Theorem 1, <https://doi.org/10.48550/arXiv.2004.12541>.
