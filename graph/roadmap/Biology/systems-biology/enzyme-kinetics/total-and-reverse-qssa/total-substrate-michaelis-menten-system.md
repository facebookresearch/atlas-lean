# Total-substrate reformulation of Michaelis–Menten kinetics

Replacing free substrate $s$ by total substrate $\bar{s} = s + c$ transforms the Michaelis–Menten mass-action ODEs into a system whose complex nullcline defines the total quasi-steady-state complex concentration $c_{\mathrm{tQSS}}(\bar{s})$, the root of a quadratic equation.

**Definition.** In the irreversible Michaelis–Menten mechanism $E + S \rightleftharpoons C \to E + P$ with rate constants $k_1, k_2 > 0$, $k_{-1} \ge 0$, Michaelis constant $K_M = (k_{-1} + k_2) / k_1 > 0$, and conserved total enzyme $e_0 = e + c > 0$, define the **total substrate concentration** $\bar{s} = s + c$.

1. **Transformed ODE system:** substituting $s = \bar{s} - c$ into the [Michaelis–Menten mass-action system](../michaelis-menten-kinetics-and-the-quasi-steady-s/is-solution.md) gives (Borghans, de Boer and Segel, Eqs. (13a, b))

$$\frac{d\bar{s}}{dt} = -k_2\, c, \qquad \frac{dc}{dt} = k_1\,\bigl((e_0 - c)(\bar{s} - c) - K_M\, c\bigr).$$

2. **Total QSSA:** the **total quasi-steady-state approximation** (tQSSA) of Borghans, de Boer and Segel replaces the second equation by its quasi-steady state, the quadratic equation $c^2 - (e_0 + K_M + \bar{s}) c + e_0 \bar{s} = 0$ (Ciliberto et al., Eq. (1)), and keeps $\frac{d\bar{s}}{dt} = -k_2\, c$ (Eq. (2)). The **total QSSA complex concentration** is its lower root (Borghans, de Boer and Segel, the remark after Eq. (15): one takes the negative square root)

$$c_{\mathrm{tQSS}}(\bar{s}) = \frac{1}{2}\left(e_0 + K_M + \bar{s} - \sqrt{(e_0 + K_M + \bar{s})^2 - 4 e_0 \bar{s}}\right) \qquad (\bar{s} \ge 0),$$

and the **total QSSA reduced substrate ODE** is $\frac{d\bar{s}}{dt} = -k_2\, c_{\mathrm{tQSS}}(\bar{s})$.

## Sources

- C. Ciliberto, F. Capuani and J. J. Tyson, "Modeling networks of coupled enzymatic reactions using the total quasi-steady state approximation", *PLoS Computational Biology* 3(3) (2007), e45, section "The Total QSSA for Enzyme-Catalyzed Reactions", Eqs. (1)–(2). <https://doi.org/10.1371/journal.pcbi.0030045>
- J. A. M. Borghans, R. J. de Boer and L. A. Segel, "Extending the quasi-steady state approximation by changing variables", *Bulletin of Mathematical Biology* 58(1) (1996), 43–63, Section 2.1, Eqs. (12), (13a, b) and (15), with the remark after Eq. (15) that the negative square root is taken. <https://doi.org/10.1007/BF02458281>
