# Validity criterion and Padé approximation of the total QSSA

The total QSSA complex root $c_{\mathrm{tQSS}}(\bar{s})$ lies in $[0, \min(e_0, \bar{s})]$ for all $\bar{s} \ge 0$, its Padé approximant $e_0 \bar{s} / (e_0 + K_M + \bar{s})$ bounds it from below, and the Borghans–de Boer–Segel parameter $\varepsilon_{\mathrm{BdBS}}$ gives a sufficient condition for its validity.

**Setting.** Consider the total-substrate Michaelis–Menten system with $k_1, k_2 > 0$, $k_{-1} \ge 0$, $K_M = (k_{-1} + k_2)/k_1 > 0$, catalytic constant $K_c = k_2 / k_1 > 0$, total enzyme $e_0 > 0$, and initial total substrate $s_0 > 0$. Define the **Padé approximant** and the **Borghans–de Boer–Segel parameter** by

$$c_{\mathrm{Pad\acute{e}}}(\bar{s}) = \frac{e_0 \bar{s}}{e_0 + K_M + \bar{s}}, \qquad \varepsilon_{\mathrm{BdBS}} = \frac{K_c\, e_0}{(e_0 + K_M + s_0)^2}.$$

The condition $\varepsilon_{\mathrm{BdBS}} \ll 1$ is the sufficient condition for the validity of the tQSSA derived by Borghans, de Boer and Segel (1996), in the form given by Kumar and Josić (2011, eq. (2.14)). It is not Tzafriri's parameter.

**Theorem (Bounds of the tQSSA).**

1. **Discriminant positivity and physical bounds:** For every $\bar{s} \ge 0$,

$$(e_0 + K_M + \bar{s})^2 - 4 e_0 \bar{s} = (e_0 - \bar{s})^2 + 2 K_M(e_0 + \bar{s}) + K_M^2 > 0,$$

and $0 \le c_{\mathrm{tQSS}}(\bar{s}) \le \min(e_0, \bar{s})$ with strict inequalities for $\bar{s} > 0$.

2. **Padé comparison:** Defining $\eta(\bar{s}) = 4 e_0 \bar{s} / (e_0 + K_M + \bar{s})^2 \in [0, 1)$, one has

$$c_{\mathrm{tQSS}}(\bar{s}) = \frac{2}{1 + \sqrt{1 - \eta(\bar{s})}}\, c_{\mathrm{Pad\acute{e}}}(\bar{s}),$$

hence for every $\bar{s} > 0$,

$$c_{\mathrm{Pad\acute{e}}}(\bar{s}) \le c_{\mathrm{tQSS}}(\bar{s}) < 2\, c_{\mathrm{Pad\acute{e}}}(\bar{s}),$$

with $c_{\mathrm{tQSS}} / c_{\mathrm{Pad\acute{e}}} \to 1$ as $\eta \to 0$.

## Expansion

**Uniform enzyme bound.** Derived here, not stated in a source read for this page: by AM–GM on $e_0 + (K_M + s_0) \ge 2\sqrt{e_0(K_M + s_0)}$,

$$\varepsilon_{\mathrm{BdBS}} \le \frac{K_c}{4(K_M + s_0)} < \frac{K_c}{4 K_M} = \frac{k_2}{4(k_{-1} + k_2)} \le \frac{1}{4},$$

independent of $e_0 > 0$. Unlike the standard QSSA parameter $e_0 / (K_M + s_0)$, which diverges as $e_0 \to \infty$, $\varepsilon_{\mathrm{BdBS}} \to 0$ both as $e_0 \to 0$ and as $e_0 \to \infty$.

## Depends on

- [Total-substrate reformulation of Michaelis–Menten kinetics](total-substrate-michaelis-menten-system.md)
- [Segel–Slemrod small parameter](../michaelis-menten-kinetics-and-the-quasi-steady-s/the-michaelis-menten-qssa-contract-small-paramet/qssa-epsilon.md)

## Proof depends on

- [Total-substrate reformulation of Michaelis–Menten kinetics](total-substrate-michaelis-menten-system.md)

## Sources

- J. A. M. Borghans, R. J. de Boer, and L. A. Segel, "Extending the quasi-steady state approximation by changing variables", *Bulletin of Mathematical Biology* 58(1) (1996), 43–63, Secs. 2–3, Eqs. (11)–(18). <https://doi.org/10.1007/bf02458281>
- A. Kumar and K. Josić, "Reduced models of networks of coupled enzymatic reactions", arXiv:1101.1104 (2011), eq. (2.14). <https://arxiv.org/abs/1101.1104>
- A. R. Tzafriri, "Michaelis–Menten kinetics at high enzyme concentrations", *Bulletin of Mathematical Biology* 65(6) (2003), 1111–1129, Sec. 2, Eqs. (14)–(25). <https://doi.org/10.1016/S0092-8240(03)00059-4>
