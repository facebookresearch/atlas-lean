# Paired sensitivity indices of R0 sum to one

This page is about the normalized sensitivity indices of the basic reproduction number of the COVID-19 compartmental model with super-spreaders and hospital transmission. It looks at the indices for the two progression proportions and for the two transmission coefficients.

**Setting.** In the compartmental model with susceptible, exposed, symptomatic infectious, super-spreader, asymptomatic, hospitalized, recovered and dead classes, $\beta > 0$ is the transmission coefficient of symptomatic individuals and $\beta' > 0$ is the higher transmission coefficient of super-spreaders. $l \ge 0$ is the relative transmissibility of hospitalized patients. $\rho_1, \rho_2 \ge 0$, with $\rho_1 + \rho_2 \le 1$, are the proportions of exposed individuals who become symptomatic and super-spreaders. $\gamma_a$ is the hospitalization rate, $\gamma_i$ is the recovery rate without hospitalization and $\gamma_r$ is the recovery rate in hospital. $\delta_i$, $\delta_p$, $\delta_h$ are the disease-induced death rates of symptomatic, super-spreader and hospitalized individuals. All rates are positive. Write $\varpi_i = \gamma_a + \gamma_i + \delta_i$, $\varpi_p = \gamma_a + \gamma_i + \delta_p$, $\varpi_h = \gamma_r + \delta_h$. The basic reproduction number of the model is

$$R_0 = \frac{\beta\rho_1\,(\gamma_a l + \varpi_h)}{\varpi_i\,\varpi_h} + \frac{(\beta\gamma_a l + \beta'\varpi_h)\,\rho_2}{\varpi_p\,\varpi_h} .$$

The coefficients of $\rho_1$ and $\rho_2$ in this formula are positive, so $R_0 > 0$ exactly when $\rho_1 + \rho_2 > 0$. For a parameter $\theta$ of the model with respect to which $R_0$ is differentiable, and when $R_0 \ne 0$, the normalized forward sensitivity index of $R_0$ with respect to $\theta$ is $\Upsilon_\theta = (\partial R_0/\partial\theta)(\theta/R_0)$. This is the ratio of the relative change in $R_0$ to the relative change in $\theta$. In particular, $\Upsilon_{\rho_1}$, $\Upsilon_{\rho_2}$, $\Upsilon_\beta$ and $\Upsilon_{\beta'}$ are this index for $\theta = \rho_1$, $\rho_2$, $\beta$ and $\beta'$:

$$\Upsilon_{\rho_1} = \frac{\partial R_0}{\partial \rho_1}\frac{\rho_1}{R_0}, \quad \Upsilon_{\rho_2} = \frac{\partial R_0}{\partial \rho_2}\frac{\rho_2}{R_0}, \quad \Upsilon_{\beta} = \frac{\partial R_0}{\partial \beta}\frac{\beta}{R_0}, \quad \Upsilon_{\beta'} = \frac{\partial R_0}{\partial \beta'}\frac{\beta'}{R_0}.$$

**Proposition.** Assume $\rho_1 + \rho_2 > 0$, so that $R_0 > 0$. $R_0$ is linear in $(\rho_1, \rho_2)$ and in $(\beta, \beta')$; consequently the normalized sensitivity indices $\Upsilon_\theta = (\partial R_0/\partial \theta)(\theta/R_0)$ satisfy $\Upsilon_{\rho_1} + \Upsilon_{\rho_2} = 1$ and $\Upsilon_\beta + \Upsilon_{\beta'} = 1$.

## Depends on

- [R0 of the super-spreader COVID-19 model](r0-of-the-super-spreader-covid-19-model.md)

## Proof depends on

- [R0 of the super-spreader COVID-19 model](r0-of-the-super-spreader-covid-19-model.md)

## Expansion

The identities are Euler's identity for functions homogeneous of degree one in the given pair of parameters. They are derived here from the source's formula for $R_0$ and its definition of the sensitivity index, but the source does not state them. The source's Table 2 gives $0.941$ and $0.059$ for $\rho_1$ and $\rho_2$, which sum to 1. It gives $0.963$ and $0.366$ for $\beta$ and $\beta'$, which do not sum to 1, so that table does not support the second identity.

## Sources

- F. Ndaïrou, I. Area, J. J. Nieto, D. F. M. Torres, "Mathematical modeling of COVID-19 transmission dynamics with a case study of Wuhan", Chaos, Solitons & Fractals 135 (2020) 109846, Section 3.1, Eq. (4), and Section 4, Definition 1.1, <https://doi.org/10.1016/j.chaos.2020.109846> (PMC7184012).
