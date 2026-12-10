# Existence and uniqueness of SEIQRP equilibria

This page concerns the equilibria of the fractional-order SEIQRP epidemic model with general incidence. It asks which equilibria the model has, how many endemic equilibria there are, and how the basic reproduction number decides this.

**Model.** Let $D^\alpha$ be the Caputo derivative of order $\alpha \in (0,1]$. For $\alpha<1$ it is $D^\alpha x(t) = \frac{1}{\Gamma(1-\alpha)}\int_0^t (t-\xi)^{-\alpha}x'(\xi)\,d\xi$, and for $\alpha=1$ it is the ordinary derivative. The SEIQRP model has susceptible $S$, exposed $E$ (infectious during incubation), symptomatic infectious $I$, quarantined $Q$, recovered $R$ and protected (insusceptible) $P$ classes:

$$D^\alpha S = \Lambda - \beta_1 f_1(S)g_1(I) - \beta_2 f_2(S)g_2(E) - (\mu+\rho)S,$$

$$D^\alpha E = \beta_1 f_1(S)g_1(I) + \beta_2 f_2(S)g_2(E) - (\epsilon+\mu)E,$$

$$D^\alpha I = \epsilon E - (\delta+\mu)I,\qquad D^\alpha Q = \delta I - (\lambda+\kappa+\mu)Q,\qquad D^\alpha R = \lambda Q - \mu R,\qquad D^\alpha P = \rho S - \mu P .$$

Here $\Lambda$ is the inflow of susceptible individuals. $\beta_1$ and $\beta_2$ are the infection rates of the symptomatic infectious and of the exposed individuals. $\rho$ is the protection rate and $\epsilon$ is the incubation rate. $\delta$ is the rate at which symptomatic infections are diagnosed and quarantined. $\lambda$ and $\kappa$ are the cure rate and the disease death rate of quarantined individuals, and $\mu$ is the natural mortality rate.

The incidence functions satisfy $f_i(0) = g_i(0) = 0$; they are positive and strictly increasing for positive arguments; and $g_1'(I) \le g_1(I)/I$ and $g_2'(E)\le g_2(E)/E$ (concave-type incidence). The disease-free equilibrium is $M_0 = (S_0, 0, 0, 0, 0, \rho S_0/\mu)$ with $S_0 = \Lambda/(\mu+\rho)$.

**Basic reproduction number.**

$$\mathcal{R}_0 = \frac{\epsilon\beta_1}{(\mu+\epsilon)(\mu+\delta)}f_1(S_0)g_1'(0) + \frac{\beta_2}{\mu+\epsilon}f_2(S_0)g_2'(0).$$

The first term counts infections caused after symptom onset, and the second counts infections caused during incubation.

**Theorem.** The disease-free equilibrium $M_0$ always exists. If $\mathcal{R}_0 > 1$, there is in addition a unique endemic equilibrium $M_* = (S_*, E_*, I_*, Q_*, R_*, P_*)$ with $S_* = (\Lambda - (\mu+\epsilon)E_*)/(\mu+\rho)$, $I_* = \epsilon E_*/(\mu+\delta)$, $Q_* = \delta I_*/(\mu+\lambda+\kappa)$, $R_* = \lambda Q_*/\mu$ and $P_* = \rho S_*/\mu$.

## Expansion

Endemic equilibria correspond to positive zeros of a scalar function $\varphi(E)$ with $\varphi(0)=0$ and $\varphi'(0) = (\mu+\epsilon)(\mathcal{R}_0-1)$. The monotonicity and concavity hypotheses on the incidence functions give existence and uniqueness of that zero when $\mathcal{R}_0>1$.

## Sources

- C. Xu, Y. Yu, Y. Chen and Z. Lu, "Forecast analysis of the epidemics trend of COVID-19 in the United States by a generalized fractional-order SEIR model", arXiv:2004.12541 (2020), Section 3.1, Theorem 2, <https://doi.org/10.48550/arXiv.2004.12541>.
