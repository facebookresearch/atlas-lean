# The optimal replacement rate with home production

Modify the [generic matching model with unemployment insurance](../optimal-unemployment-insurance-in-a-matching-model/generic-matching-model-with-unemployment-insurance.md) as follows. An unemployed worker with benefit consumption $c$ also
produces $h \ge 0$ at home at utility cost $\lambda(h)$, with $\lambda$ differentiable, increasing and convex and $\lambda(0) = 0$, and gets $U(c + h) - \lambda(h)$; for $c$
near $c^u$, $h^s(c) > 0$ maximizes this over $h \ge 0$, so that $\lambda'(h^s(c)) = U'(c + h^s(c))$. Write $V(c) = U(c + h^s(c)) - \lambda(h^s(c))$,
$c^h = c^u + h^s(c^u)$, and let the utility gain from work be $\Delta U^h = U(c^e) - V(c^u)$, which replaces $\Delta U$ in effort supply, labor supply, the
equilibrium and social welfare $SW = l\,\Delta U^h + V(c^u) - \psi(e)$; the budget constraint $y(n) = l\,c^e + (1 - l)\,c^u$ is unchanged, with
$c^e = U^{-1}(V(c^u) + \Delta U^h)$. Redefine $\phi$ by $1/\phi = l/U'(c^e) + (1 - l)/U'(c^h)$ and $\varepsilon^m$, $\varepsilon^M$, $\varepsilon^f$ with $\Delta U^h$ in place of $\Delta U$.
Suppose that $h^s$ is continuous near $c^u$ and differentiable at $c^u$, that $c^h$ lies in the interval $J$ on which $U$ is a differentiable
bijection with $U' > 0$, and that the hypotheses of [the optimal replacement rate](../optimal-replacement-rate-in-a-matching-model/optimal-replacement-rate-is-baily-chetty-plus-a-correction.md) hold for this model at $\Delta U^{h*}$ (with $\Delta U^h$ in place
of $\Delta U$ and the hypotheses on $U$ at $c^u$ replaced by $V$ being strictly increasing and continuous near $c^u$ and differentiable at $c^u$ with $V'(c^u) = U'(c^h) > 0$). Then

$$R = \frac{l}{\varepsilon^m}\,\frac{\Delta U^h}{w}\Big[\frac{1}{U'(c^e)} - \frac{1}{U'(c^h)}\Big] + \Big[1 - \frac{\varepsilon^M}{\varepsilon^m}\Big]\frac{1}{1 + \varepsilon^f}\Big[\frac{\Delta U^h}{\phi\,w} + (1 + \varepsilon^f)\,R - \frac{\eta}{1 - \eta}\,\tau(\theta)\Big].$$

## Proof

The source's footnote 8: since unemployed workers choose home production to maximize $U(c^u + h) - \lambda(h)$, the envelope theorem says
that changes in $h^s$ affect neither social welfare nor the consumption of employed workers, so the derivations of
[the partial derivatives of social welfare](../welfare-effects-of-tightness-in-a-matching-model/partial-derivatives-of-social-welfare-in-the-matching-model.md)
remain valid once $\Delta U$ and $U'(c^u)$ are replaced by $\Delta U^h$ and $U'(c^h)$, and the formula follows as in
[the optimal replacement rate](../optimal-replacement-rate-in-a-matching-model/optimal-replacement-rate-is-baily-chetty-plus-a-correction.md).

## Depends on

- [The generic matching model with unemployment insurance](../optimal-unemployment-insurance-in-a-matching-model/generic-matching-model-with-unemployment-insurance.md)
- [The optimal replacement rate is the Baily–Chetty rate plus a correction](../optimal-replacement-rate-in-a-matching-model/optimal-replacement-rate-is-baily-chetty-plus-a-correction.md)

## Proof depends on

- [Partial derivatives of social welfare in the matching model](../welfare-effects-of-tightness-in-a-matching-model/partial-derivatives-of-social-welfare-in-the-matching-model.md)
- [The optimal replacement rate is the Baily–Chetty rate plus a correction](../optimal-replacement-rate-in-a-matching-model/optimal-replacement-rate-is-baily-chetty-plus-a-correction.md)

## Sources

- Camille Landais, Pascal Michaillat and Emmanuel Saez, "A Macroeconomic Approach to Optimal Unemployment Insurance: Theory", *American Economic Journal: Economic Policy* 10(2) (2018), 152–181, <https://doi.org/10.1257/pol.20150088>, Section V.A, equation (32), the formula with home production, and footnote 8. The continuity and differentiability of $h^s$, an interior optimum $h^s > 0$ and $c^h \in J$ are stated as hypotheses.
  Source version: the authors' accepted version ("Article (Accepted version)", refereed), London School of Economics Research Online eprint 88304, <https://eprints.lse.ac.uk/88304/>; the section and equation locators above were read there.
