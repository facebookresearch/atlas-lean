# Disease-free stability of the SEIQRP model

This page concerns the disease-free equilibrium of the fractional-order SEIQRP epidemic model with general incidence. It asks when this equilibrium is locally stable, how the basic reproduction number decides this, and whether the answer depends on the derivative order.

**Model.** Let $D^\alpha$ be the Caputo derivative of order $\alpha \in (0,1]$. For $\alpha<1$ it is $D^\alpha x(t) = \frac{1}{\Gamma(1-\alpha)}\int_0^t (t-\xi)^{-\alpha}x'(\xi)\,d\xi$, and for $\alpha=1$ it is the ordinary derivative. The SEIQRP model has susceptible $S$, exposed $E$ (infectious during incubation), symptomatic infectious $I$, quarantined $Q$, recovered $R$ and protected (insusceptible) $P$ classes:

$$D^\alpha S = \Lambda - \beta_1 f_1(S)g_1(I) - \beta_2 f_2(S)g_2(E) - (\mu+\rho)S,$$

$$D^\alpha E = \beta_1 f_1(S)g_1(I) + \beta_2 f_2(S)g_2(E) - (\epsilon+\mu)E,$$

$$D^\alpha I = \epsilon E - (\delta+\mu)I,\qquad D^\alpha Q = \delta I - (\lambda+\kappa+\mu)Q,\qquad D^\alpha R = \lambda Q - \mu R,\qquad D^\alpha P = \rho S - \mu P .$$

Here $\Lambda$ is the inflow of susceptible individuals. $\beta_1$ and $\beta_2$ are the infection rates of the symptomatic infectious and of the exposed individuals. $\rho$ is the protection rate and $\epsilon$ is the incubation rate. $\delta$ is the rate at which symptomatic infections are diagnosed and quarantined. $\lambda$ and $\kappa$ are the cure rate and the disease death rate of quarantined individuals, and $\mu$ is the natural mortality rate.

The incidence functions satisfy $f_i(0) = g_i(0) = 0$; they are positive and strictly increasing for positive arguments; and $g_1'(I) \le g_1(I)/I$ and $g_2'(E)\le g_2(E)/E$ (concave-type incidence). The disease-free equilibrium is $M_0 = (S_0, 0, 0, 0, 0, \rho S_0/\mu)$ with $S_0 = \Lambda/(\mu+\rho)$.

**Basic reproduction number.**

$$\mathcal{R}_0 = \frac{\epsilon\beta_1}{(\mu+\epsilon)(\mu+\delta)}f_1(S_0)g_1'(0) + \frac{\beta_2}{\mu+\epsilon}f_2(S_0)g_2'(0).$$

The first term counts infections caused after symptom onset, and the second counts infections caused during incubation.

**Theorem.** $M_0$ is locally asymptotically stable if $\mathcal{R}_0 < 1$ and unstable if $\mathcal{R}_0 > 1$, for every order $\alpha \in (0,1]$.

## Expansion

At $M_0$ the characteristic polynomial factors as $(s+\mu)^2(s+\mu+\rho)(s+\mu+\lambda+\kappa)H_1(s)$. The quadratic $H_1$ has positive discriminant $(\delta - \epsilon + \beta_2 f_2(S_0)g_2'(0))^2 + 4\epsilon\beta_1 f_1(S_0)g_1'(0)$, so both of its roots are real. Their product is $(\mu+\delta)(\mu+\epsilon)(1-\mathcal{R}_0)$. Hence when $\mathcal{R}_0<1$ all six eigenvalues are negative reals, and when $\mathcal{R}_0>1$ one eigenvalue is positive. Matignon's criterion, that $D^\alpha x = Ax$ is asymptotically stable if and only if every eigenvalue satisfies $|\arg s| > \alpha\pi/2$, then gives stability or instability independently of $\alpha$, since negative reals have argument $\pi$ and a positive root has argument $0$.

## Sources

- C. Xu, Y. Yu, Y. Chen and Z. Lu, "Forecast analysis of the epidemics trend of COVID-19 in the United States by a generalized fractional-order SEIR model", arXiv:2004.12541 (2020), Section 3.2, Theorem 3, <https://doi.org/10.48550/arXiv.2004.12541>.
