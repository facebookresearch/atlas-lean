# Closed-form value function for abatement and permit trading

Let $r, \nu, \varrho, T > 0$ and $0 \le t_0 < T$, and let $\sigma^i$ and $\sigma^I$ be real functions that are continuous on $[0, T]$ and vanish on $[t_0, T]$. Write $h_t = r e^{rt}/(e^{rT} - e^{rt})$, and let

$$
w(t, R, p, \pi) = \frac{r \nu \varrho R^2}{(e^{rT} - e^{rt})(\nu + \varrho)} + e^{-rt}\Big(\pi + \frac{\varrho (p - \pi)}{\nu + \varrho}\Big) R + \frac{(1 - e^{r(T-t)})(p - \pi)^2}{4 r e^{rt} (\nu + \varrho)} + \int_t^T C_s\, ds,
$$

where, for $0 \le s < T$,

$$
C_s = \frac{r \nu \varrho (\sigma^i_s)^2}{(e^{rT} - e^{rs})(\nu + \varrho)} + \frac{2\varrho^2 h_s \sigma^i_s \sigma^I_s e^{-rs}}{\nu + \varrho} + \frac{\varrho^2 h_s^2 (\sigma^I_s)^2 (1 - e^{r(T-s)})}{r e^{rs} (\nu + \varrho)},
$$

and $C_T = 0$; this is the continuous extension, because $C_s = 0$ for $t_0 \le s < T$.

Consider the equation

$$
0 = e^{rt}\big(D_t w + r p\, D_p w + r \pi\, D_\pi w\big) + \frac{e^{rt}}{2}\Big((\sigma^i_t)^2 D_R^2 w + 4\varrho h_t \sigma^i_t \sigma^I_t D_p D_R w + 4\varrho^2 h_t^2 (\sigma^I_t)^2 D_p^2 w\Big) - \frac{(e^{rt} D_R w - \pi)^2}{4\varrho} - \frac{(p - e^{rt} D_R w)^2}{4\nu}.
$$

**Theorem.** For $0 \le t < T$, $C$ is integrable on $[t, T]$. For $0 < t < T$ and all $R, p, \pi$, the function $w$ has the partial derivatives $D_t w$, $D_R w$, $D_p w$, $D_\pi w$, $D_R^2 w$, $D_p D_R w$ and $D_p^2 w$ at $(t, R, p, \pi)$, satisfies the equation there, and

$$
\frac{e^{rt} D_R w - \pi}{2\varrho} = \frac{p - \pi}{2(\nu + \varrho)} + \frac{\nu}{\nu + \varrho} h_t R, \qquad \frac{p - e^{rt} D_R w}{2\nu} = \frac{p - \pi}{2(\nu + \varrho)} - \frac{\varrho}{\nu + \varrho} h_t R.
$$

With $p$ and $\pi$ fixed, $w(t, 0, p, \pi) \to 0$ as $t \uparrow T$, and $w(t, R, p, \pi) \to +\infty$ as $t \uparrow T$ for every $R \ne 0$.

## Sources

- S. Kollenberg and L. Taschini, "Emissions trading systems with cap adjustments", *Journal of Environmental Economics and Management* 80:20–36, 2016, <https://doi.org/10.1016/j.jeem.2016.09.003>; author's accepted manuscript on the LSE repository: Appendix A (cost function, state dynamics, equations (7)–(10), Lemma 1 and Theorem 2 with the feedback strategies).
