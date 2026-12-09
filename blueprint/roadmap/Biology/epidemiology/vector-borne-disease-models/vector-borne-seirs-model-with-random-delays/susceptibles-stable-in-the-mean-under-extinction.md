# Susceptibles stable in the mean under extinction

When the infection dies out in a vector-borne SEIRS model with random incubation and immunity delays, how do the susceptible hosts behave over long times? This page describes the long-run time average of the susceptible host population under the conditions that make the infection die out.

**Model.** Consider a dimensionless model of a vector-borne infection in which only the host compartments $S, E, I, R$ (susceptible, exposed, infectious and removed hosts) are tracked and the infectious vector population at time $t$ is taken proportional to the infectious host population one vector incubation period earlier. Three delays are random: the incubation period $T_1$ in the vector with density $f_{T_1}$ on $[t_0, h_1]$, the incubation period $T_2$ in the host with density $f_{T_2}$ on $[t_0, h_2]$, and the immunity period $T_3$ with density $f_{T_3}$ on $[t_0, \infty)$. Host births occur at constant rate $B$, natural and disease deaths at rates $\mu$ and $d$, recovery at rate $\alpha$, vector deaths at rate $\mu_v$, and $\beta > 0$ is the effective contact rate. After normalisation $B/\mu = 1$. The decoupled $S$–$I$ system is

$$
\frac{dS}{dt} = B - \beta S(t)\int_{t_0}^{h_1} f_{T_1}(s)e^{-\mu_v s}G(I(t-s))\,ds - \mu S(t) + \alpha\int_{t_0}^{\infty} f_{T_3}(r)e^{-\mu r}I(t-r)\,dr,
$$

$$
\frac{dI}{dt} = \beta\int_{t_0}^{h_2}\int_{t_0}^{h_1} f_{T_2}(u)f_{T_1}(s)e^{-\mu_v s-\mu u}S(t-u)G(I(t-s-u))\,ds\,du - (\mu+d+\alpha)I(t),
$$

with continuous positive initial histories in a fading-memory space. The incidence function $G$ satisfies $G(0) = 0$; $G$ is strictly monotone, $C^2$ and strictly concave on $[0,\infty)$; $\lim_{I\to\infty}G(I) < \infty$; $G(I) \le I$; and $\left(\frac{G(x)}{x} - \frac{G(y)}{y}\right)(G(x) - G(y)) \le 0$ for $x, y \ge 0$. An example is $G(x) = x/(1+\theta x)$ with $\theta > 0$.

Define the constant-delay basic reproduction number and the expected survival probability rate (ESPR) of the parasite over its life cycle,

$$
R_0^* = \frac{\beta}{\mu + d + \alpha}, \qquad \mathbb{E}\left(e^{-(\mu_v T_1 + \mu T_2)}\right) = \int_{t_0}^{h_2}\int_{t_0}^{h_1} e^{-\mu_v s - \mu u}f_{T_1}(s)f_{T_2}(u)\,ds\,du \in (0,1].
$$

**Theorem.** If either $R_0^* < 1$, or $R_0^* \ge 1$ and $\mathbb{E}\left(e^{-(\mu_v T_1+\mu T_2)}\right) < 1/R_0^*$, then the susceptibles are stable in the mean, $\lim_{t\to\infty}\frac1t\int_{t_0}^t S(\xi)\,d\xi = B/\mu = 1$.

## Expansion

The result follows from integrating the $S$ equation once $I \to 0$ exponentially.

## Sources

- Divine Wanduku, "Some asymptotic properties of SEIRS models with nonlinear incidence and random delays", arXiv:1809.08951 (2018), Theorem 5.1, <https://doi.org/10.48550/arXiv.1809.08951>. Published version: Divine Wanduku, B. O. Oluyede, Nonlinear Analysis: Modelling and Control 25(3) (2020), 461–481, <https://doi.org/10.15388/namc.2020.25.16660>; the locator above refers to the arXiv version.
