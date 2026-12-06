# Total-substrate reformulation of Michaelis–Menten kinetics

Replacing free substrate $s$ by total substrate $\bar{s} = s + c$ transforms the Michaelis–Menten mass-action ODEs into a slow–fast system whose complex nullcline defines the quadratic total quasi-steady-state complex concentration $c_{\mathrm{tQSS}}(\bar{s})$, valid even when enzyme concentration is comparable to substrate.

**Definition.** In the irreversible Michaelis–Menten mechanism $E + S \rightleftharpoons C \to E + P$ with rate constants $k_1, k_2 > 0$, $k_{-1} \ge 0$, Michaelis constant $K_M = (k_{-1} + k_2) / k_1 > 0$, and conserved total enzyme $e_0 = e + c > 0$, define the **total substrate concentration** $\bar{s} = s + c$.

1. **Exact transformed ODE system:** On the invariant triangle $0 \le c \le \min(e_0, \bar{s})$,

$$\frac{d\bar{s}}{dt} = -k_2\, c, \qquad \frac{dc}{dt} = k_1\,\bigl((e_0 - c)(\bar{s} - c) - K_M\, c\bigr).$$

2. **Total QSS complex manifold:** Setting $\frac{dc}{dt} = 0$ yields the quadratic equation $c^2 - (e_0 + K_M + \bar{s}) c + e_0 \bar{s} = 0$. Its physically admissible lower root is the **total QSSA complex concentration**

$$c_{\mathrm{tQSS}}(\bar{s}) = \frac{1}{2}\left(e_0 + K_M + \bar{s} - \sqrt{(e_0 + K_M + \bar{s})^2 - 4 e_0 \bar{s}}\right) \qquad (\bar{s} \ge 0),$$

and the **total QSSA reduced substrate ODE** is $\frac{d\bar{s}}{dt} = -k_2\, c_{\mathrm{tQSS}}(\bar{s})$.

## Depends on

- [Solution of the Michaelis–Menten mass-action system](../michaelis-menten-kinetics-and-the-quasi-steady-s/is-solution.md)
- [Michaelis constant](../michaelis-menten-kinetics-and-the-quasi-steady-s/michaelis-constant.md)

## Proof depends on

None.

## Sources

- J. A. M. Borghans, R. J. de Boer, and L. A. Segel, "Extending the quasi-steady state approximation by changing variables", *Bulletin of Mathematical Biology* 58(1) (1996), 43–63, Sec. 2, Eqs. (6)–(10). <https://doi.org/10.1007/bf02458281>
- A. R. Tzafriri, "Michaelis–Menten kinetics at high enzyme concentrations", *Bulletin of Mathematical Biology* 65(6) (2003), 1111–1129, Sec. 2, Eqs. (7)–(13). <https://doi.org/10.1016/S0092-8240(03)00059-4>
