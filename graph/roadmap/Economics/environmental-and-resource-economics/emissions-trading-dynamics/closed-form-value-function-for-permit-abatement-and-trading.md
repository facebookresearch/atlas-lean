# Closed-form value function for abatement and permit trading

In the continuous-time permit-market model of Kollenberg and Taschini, a firm $i$ in a single compliance period $[0, T]$ chooses an abatement rate $\alpha$ and a net permit sale rate $\beta$, with instantaneous cost

$$
v(\alpha, \beta) = \Pi_t \alpha + \varrho \alpha^2 - P_t \beta + \nu \beta^2, \qquad \varrho, \nu > 0,
$$

where $\Pi_t$ is the intercept of the marginal abatement cost curve and $P_t$ the permit price. With risk-free rate $r > 0$ and $h_t = r e^{rt}/(e^{rT} - e^{rt})$, the firm observes the state $(R^i_t, P_t, \Pi_t)$, which follows

$$
dR^i_t = (\beta_t - \alpha_t)\,dt + \sigma^i_t\, dW_t, \qquad dP_t = r P_t\,dt + 2\varrho h_t \sigma^I_t\, dW_t, \qquad d\Pi_t = r \Pi_t\, dt,
$$

where $R^i_t$ is the expected residual abatement the firm still has to achieve, $W$ is a Brownian motion, and $\sigma^i$, $\sigma^I$ are deterministic and bounded and vanish on $[\tilde t, T]$ for some $\tilde t < T$ (emissions stop being recorded shortly before the compliance date). The firm minimizes $\mathbb{E}_t \int_t^T e^{-rs} v(\alpha_s, \beta_s)\, ds$ subject to $\mathbb{E}_t[R^i_T] = 0$. Its Hamilton–Jacobi–Bellman equation, after minimizing over $(a, b)$ at $a = (e^{rt} D_R w - \pi)/(2\varrho)$ and $b = (p - e^{rt} D_R w)/(2\nu)$, reads

$$
0 = e^{rt}\big(D_t w + r p\, D_p w + r \pi\, D_\pi w\big) + \frac{e^{rt}}{2}\Big((\sigma^i_t)^2 D_R^2 w + 4\varrho h_t \sigma^i_t \sigma^I_t D_p D_R w + 4\varrho^2 h_t^2 (\sigma^I_t)^2 D_p^2 w\Big) - \frac{(e^{rt} D_R w - \pi)^2}{4\varrho} - \frac{(p - e^{rt} D_R w)^2}{4\nu},
$$

with the singular terminal condition $\lim_{t \uparrow T} w(t, R, p, \pi) = 0$ if $R = 0$ and $= \infty$ if $R \ne 0$.

**Theorem.** The function

$$
w(t, R, p, \pi) = \frac{r \nu \varrho R^2}{(e^{rT} - e^{rt})(\nu + \varrho)} + e^{-rt}\Big(\pi + \frac{\varrho (p - \pi)}{\nu + \varrho}\Big) R + \frac{(1 - e^{r(T-t)})(p - \pi)^2}{4 r e^{rt} (\nu + \varrho)} + \int_t^T C_s\, ds,
$$

$$
C_s = \frac{r \nu \varrho (\sigma^i_s)^2}{(e^{rT} - e^{rs})(\nu + \varrho)} + \frac{2\varrho^2 h_s \sigma^i_s \sigma^I_s e^{-rs}}{\nu + \varrho} + \frac{\varrho^2 h_s^2 (\sigma^I_s)^2 (1 - e^{r(T-s)})}{r e^{rs} (\nu + \varrho)},
$$

solves this equation together with the terminal condition. The associated feedback rules are

$$
\alpha_t = \frac{P_t - \Pi_t}{2(\nu + \varrho)} + \frac{\nu}{\nu + \varrho} h_t R^i_t, \qquad \beta_t = \frac{P_t - \Pi_t}{2(\nu + \varrho)} - \frac{\varrho}{\nu + \varrho} h_t R^i_t.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Kollenberg and L. Taschini, "Emissions trading systems with cap adjustments", *Journal of Environmental Economics and Management* 80:20–36, 2016, <https://doi.org/10.1016/j.jeem.2016.09.003>; author's accepted manuscript on the LSE repository: Appendix A (cost function, state dynamics, equations (7)–(10), Lemma 1 and Theorem 2 with the feedback strategies).
