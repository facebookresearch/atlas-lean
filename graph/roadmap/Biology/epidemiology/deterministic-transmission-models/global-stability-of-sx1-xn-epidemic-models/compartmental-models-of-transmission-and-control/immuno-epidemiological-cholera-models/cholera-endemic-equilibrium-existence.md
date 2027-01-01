# Cholera endemic equilibrium existence

This page concerns the between-host part of an immuno-epidemiological cholera model. In this model, infected hosts are structured by immune status, and infection spreads both directly and through bacteria in the environment. The page asks when the model has an endemic equilibrium, that is, a steady state at which the infection stays present.

**Between-host model.** Infected hosts are structured by immune status $\omega \in [0,\omega_0]$, which increases at rate $g(\omega)$ derived from the within-host immune response; the pathogen load $P(\omega)$ sets infectivity and shedding. With susceptibles $S$, infected density $I(t,\omega)$, immune hosts $V$ (losing immunity at rate $\rho$) and environmental bacteria $B$:

$$
\begin{aligned}
\dot S &= r - \mu_1S - S\int_0^{\omega_0}\beta_hP(\omega)I(t,\omega)\,d\omega - \beta_eSB + \rho V,\\
\partial_tI + \partial_\omega\big(g(\omega)I\big) &= -\mu_2(\omega)I, \qquad g(0)I(t,0) = S\int_0^{\omega_0}\beta_hPI\,d\omega + \beta_eSB,\\
\dot V &= g(\omega_0)I(t,\omega_0) - (\rho + \mu_3)V, \qquad \dot B = \int_0^{\omega_0}\xi(\omega)P(\omega)I(t,\omega)\,d\omega - \sigma B .
\end{aligned}
$$

Here $r$ is the recruitment rate of susceptibles. $\mu_1$, $\mu_2(\omega)$ and $\mu_3$ are the natural death rates of susceptible, infected and immune hosts. $\beta_h$ is the direct (human-to-human) transmission rate and $\beta_e$ is the indirect (environmental) transmission rate. $\xi(\omega)$ is the rate at which infected hosts shed bacteria into the environment, and $\sigma$ is the death rate of environmental bacteria. $\omega_0$ is the immune status at which an infected host recovers.

With survival factor $\pi(\omega) = \exp\big(-\int_0^\omega\mu_2/g\big)$, the basic reproduction number is

$$ \mathcal{R}_0 = \frac{r\beta_h}{\mu_1}\int_0^{\omega_0}\frac{P(\omega)}{g(\omega)}\pi(\omega)\,d\omega + \frac{r\beta_e}{\mu_1}\int_0^{\omega_0}\frac{\xi(\omega)}{\sigma}\frac{P(\omega)}{g(\omega)}\pi(\omega)\,d\omega $$

(the direct and environmental routes). An endemic equilibrium is a steady state $\mathcal{E}^* = (S^*, I^*(\omega), V^*, B^*)$ of the system with all components positive.

**Proposition.** The endemic equilibrium exists for $\mathcal{R}_0 > 1$: the system then has a unique positive endemic equilibrium $\mathcal{E}^* = (S^*, I^*(\omega), V^*, B^*)$.

## Sources

- Beryl Musundi, "An immuno-epidemiological model linking between-host and within-host dynamics of cholera", Math. Biosci. Eng. 20(9) (2023), Section 3 (between-host model (3.1)), Section 3.3 (Existence of the Endemic Equilibrium, Proposition); preprint arXiv:2105.12675 (2021), <https://doi.org/10.48550/arXiv.2105.12675>.
