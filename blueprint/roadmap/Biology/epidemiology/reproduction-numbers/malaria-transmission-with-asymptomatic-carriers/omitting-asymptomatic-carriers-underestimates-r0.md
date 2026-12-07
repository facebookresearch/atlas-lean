# Omitting asymptomatic carriers underestimates R0

This page asks how the basic reproduction number $\mathcal R_0$ of the SEYAR malaria model changes when asymptomatic human carriers are neglected. Their transmission to mosquitoes and their recovery are set to zero, while every other parameter keeps its value.

**Setting.** The SEYAR model divides humans into the classes $S$ (susceptible), $E$ (exposed), $Y$ (symptomatic), $A$ (asymptomatic) and $R$ (recovered), with $N_H = S+E+Y+A+R$. It divides mosquitoes into susceptible, exposed and infectious classes. Its parameters are the biting rate $\sigma$, the transmission probabilities $\beta_M$ (mosquito to human) and $\beta_Y, \beta_A$ (symptomatic and asymptomatic human to mosquito), the recruitment rates $\Omega_H, \Omega_M$, the natural mortalities $\xi_H, \xi_M$, the disease death rate $\delta$, the progression rates $\gamma$ (humans, out of $E$) and $\tau$ (mosquitoes, out of the exposed class), and the recovery rates $\lambda_{YR}, \lambda_{AR}$. All these parameters are strictly positive, except $\delta$, which is non-negative. Exposed humans progress at rate $\gamma$, a proportion $u(\varepsilon)$ of them into $A$ and the rest into $Y$. Here $\varepsilon = E/N_H$ is the exposed proportion of humans and

$$u(\varepsilon) = u_{\mathrm{high}} + (u_{\mathrm{low}} - u_{\mathrm{high}})\,e^{\varepsilon_0 - \varepsilon}, \qquad \varepsilon_0 = \varepsilon(0),$$

is the proportion protected by naturally acquired immunity. In this formula, $0 \le u_{\mathrm{low}} < u_{\mathrm{high}} < 1$ are its lower and upper thresholds. The initial exposed proportion satisfies $0 \le \varepsilon_0 < \ln\big(u_{\mathrm{high}}/(u_{\mathrm{high}} - u_{\mathrm{low}})\big)$, so malaria and some immunity are present. Then the asymptomatic share of new infections at the disease-free state, $U_{\mathrm{low}} = u(\varepsilon)|_{\varepsilon = 0} = e^{\varepsilon_0}(u_{\mathrm{low}} - u_{\mathrm{high}}) + u_{\mathrm{high}}$, satisfies $0 < U_{\mathrm{low}} \le u_{\mathrm{low}}$. For a parameter configuration $p$, write $\mathcal R_0(p)$ for the basic reproduction number of the model,

$$\mathcal R_0(p) = \sqrt{K\left(\frac{\beta_A U_{\mathrm{low}}}{\lambda_{AR} + \xi_H} + \frac{\beta_Y(1 - U_{\mathrm{low}})}{\lambda_{YR} + \xi_H + \delta}\right)}, \qquad K = \frac{\sigma^2\,\tau\,\gamma\,\Omega_M\,\xi_H\,\beta_M}{\xi_M^2(\gamma + \xi_H)(\tau + \xi_M)\,\Omega_H}.$$

**A-nullified configuration.** The A-nullified dual $p_A$ of a configuration $p$ has the same value of every parameter as $p$, including $U_{\mathrm{low}}$, except that the asymptomatic transmission probability $\beta_A$ and the asymptomatic recovery rate $\lambda_{AR}$ are set to zero. It describes neglecting the transmission and recovery of asymptomatic carriers. On this page, "setting $\beta_A = 0$" and "omitting the $A$ class" both mean passing from $p$ to $p_A$. They do not mean removing the $A$ compartment and sending all exposed humans to $Y$. Thus

$$\mathcal R_0(p_A) = \sqrt{K\,\frac{\beta_Y(1 - U_{\mathrm{low}})}{\lambda_{YR} + \xi_H + \delta}}.$$

**Theorem.** For every configuration $p$ as above, $\mathcal R_0(p_A) < \mathcal R_0(p)$, because the bracket adds the positive asymptomatic term $\beta_A U_{\mathrm{low}}/(\lambda_{AR} + \xi_H)$. Thus setting $\beta_A = 0$ or omitting the $A$ class underestimates $\mathcal R_0$, and the inequality is strict.

## Depends on

- [Basic reproduction number of the next-generation matrix](../next-generation-matrix-and-the-basic-reproductio/r0.md)
- [R0 and local stability of the SEYAR model](r0-and-local-stability-of-the-seyar-model.md)

## Proof depends on

None.

## Sources

- J. B. Aguilar, J. B. Gutierrez, "An Epidemiological Model of Malaria Accounting for Asymptomatic Carriers", Bulletin of Mathematical Biology 82 (2020) 42, Section 4.3, Theorem 4, <https://doi.org/10.1007/s11538-020-00717-y> (PMC7072066).
