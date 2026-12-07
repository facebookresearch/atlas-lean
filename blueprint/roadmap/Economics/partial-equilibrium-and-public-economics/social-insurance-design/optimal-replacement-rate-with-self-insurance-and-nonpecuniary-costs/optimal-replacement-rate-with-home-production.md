# The optimal replacement rate with home production

Modify the [generic matching model with unemployment insurance](../optimal-unemployment-insurance-in-a-matching-model/generic-matching-model-with-unemployment-insurance.md) as follows. An unemployed worker with benefit consumption $c$ also
produces $h \ge 0$ at home at utility cost $\lambda(h)$, with $\lambda$ differentiable, increasing and convex and $\lambda(0) = 0$, and gets $U(c + h) - \lambda(h)$; for $c$
near $c^u$, $h^s(c) > 0$ maximizes this over $h \ge 0$, so that $\lambda'(h^s(c)) = U'(c + h^s(c))$. Write $V(c) = U(c + h^s(c)) - \lambda(h^s(c))$,
$c^h = c^u + h^s(c^u)$, and let the utility gain from work be $\Delta U^h = U(c^e) - V(c^u)$, which replaces $\Delta U$ in effort supply, labor supply, the
equilibrium and social welfare $SW = l\,\Delta U^h + V(c^u) - \psi(e)$; the budget constraint $y(n) = l\,c^e + (1 - l)\,c^u$ is unchanged, with
$c^e = U^{-1}(V(c^u) + \Delta U^h)$. Redefine $\phi$ by $1/\phi = l/U'(c^e) + (1 - l)/U'(c^h)$ and $\varepsilon^m$, $\varepsilon^M$, $\varepsilon^f$ with $\Delta U^h$ in place of $\Delta U$.
Suppose that $h^s$ is continuous near $c^u$ and differentiable at $c^u$, that $c^h$ lies in the interval $J$ on which $U$ is a differentiable
bijection with $U' > 0$, and that the hypotheses of [the optimal replacement rate](../optimal-replacement-rate-in-a-matching-model/optimal-replacement-rate-is-baily-chetty-plus-a-correction.md) hold for this model at $\Delta U^{h*}$ (with $\Delta U^h$ in place
of $\Delta U$ and the hypotheses on $U$ at $c^u$ replaced by $V$ being strictly increasing and continuous near $c^u$ and differentiable at $c^u$ with $V'(c^u) = U'(c^h) > 0$, as established in the proof). Then

$$R = \frac{l}{\varepsilon^m}\,\frac{\Delta U^h}{w}\Big[\frac{1}{U'(c^e)} - \frac{1}{U'(c^h)}\Big] + \Big[1 - \frac{\varepsilon^M}{\varepsilon^m}\Big]\frac{1}{1 + \varepsilon^f}\Big[\frac{\Delta U^h}{\phi\,w} + (1 + \varepsilon^f)\,R - \frac{\eta}{1 - \eta}\,\tau(\theta)\Big].$$

## Proof

*The function $V$.* For $c < c'$ near $c^u$,

$$V(c) = U(c + h^s(c)) - \lambda(h^s(c)) < U(c' + h^s(c)) - \lambda(h^s(c)) \le V(c'),$$

so $V$ is strictly increasing; it
is continuous near $c^u$ because $h^s$ is. By the [chain rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md), the [sum](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/sum-rule-for-derivatives.md)
and [difference](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/difference-rule-for-derivatives.md) rules and the [identity](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-the-identity.md),

$$V'(c^u) = U'(c^h)\,(1 + h^{s\prime}(c^u)) - \lambda'(h^s(c^u))\,h^{s\prime}(c^u) = U'(c^h) > 0,$$

using $\lambda'(h^s) = U'(c^h)$.

*Consumption of the employed.* Put $C(c, \Delta) = U^{-1}(V(c) + \Delta)$, defined near $(c^u, \Delta U^h)$ by continuity. As in [the partial derivatives of social
welfare](../welfare-effects-of-tightness-in-a-matching-model/partial-derivatives-of-social-welfare-in-the-matching-model.md), $U^{-1}$ is continuous with derivative $1/U'(c^e)$ at $V(c^u) + \Delta U^h$, so $C(\cdot, \Delta U^h)$ is strictly increasing and continuous near
$c^u$ with derivative $V'(c^u)/U'(c^e) = U'(c^h)/U'(c^e)$ at $c^u$, and $C(c^u, \cdot)$ has derivative $1/U'(c^e)$ at $\Delta U^h$.

*Derivatives of $c^u$.* The budget constraint reads $y(n) = l\,C(c^u, \Delta U^h) + (1 - l)\,c^u$. Its right side is strictly increasing in $c^u$, so the continuity
argument of the partial derivatives of social welfare applies unchanged. With $D(c) = C(c, \Delta U^h) - c$, $D'(c^u) = U'(c^h)/U'(c^e) - 1$, and
$1 + l\,D'(c^u) = (1 - l) + l\,U'(c^h)/U'(c^e) = U'(c^h)/\phi > 0$. The expansions of that page then give

$$U'(c^h)\,\frac{\partial c^u}{\partial\theta} = \phi\Big[y'(n)\,n'(\theta) - l'(\theta)\,(c^e - c^u)\Big], \qquad
U'(c^h)\,\frac{\partial c^u}{\partial\Delta U^h} = \phi\Big[\big(w - (c^e - c^u)\big)\frac{\partial l}{\partial\Delta U^h} - \frac{l}{U'(c^e)}\Big],$$

with $l'(\theta) = \frac{l}{\theta}(1 - \eta)(1 + \varepsilon^f)$, $\partial l/\partial\Delta U^h = (1 - l)\,\varepsilon^m/\Delta U^h$ and $y'(n)\,n'(\theta) - w\,l'(\theta) = -\frac{l}{\theta}\,\eta\,\tau\,w$, all computed there from
labor supply and production alone.

*Welfare derivatives.* In $SW = e f\,\Delta U^h + V(c^u) - \psi(e)$ the effort terms cancel by the first-order condition $\psi'(e) = f\,\Delta U^h$, and $V(c^u)$
has derivative $V'(c^u)\,\partial c^u = U'(c^h)\,\partial c^u$. With $w - (c^e - c^u) = wR$, this gives

$$\frac{\partial SW}{\partial\theta} = \frac{l}{\theta}(1 - \eta)\,\phi\,w\,E^h, \quad E^h = \frac{\Delta U^h}{\phi w} + R(1 + \varepsilon^f) - \frac{\eta}{1 - \eta}\tau, \qquad
\frac{\partial SW}{\partial\Delta U^h} = (1 - l)\,\phi\Big[\frac{w}{\Delta U^h}\,\varepsilon^m R - l\Big(\frac{1}{U'(c^e)} - \frac{1}{U'(c^h)}\Big)\Big],$$

using $1 - \phi/U'(c^e) = \phi\,(1 - l)\big(1/U'(c^h) - 1/U'(c^e)\big)$.

*Optimum.* [The elasticity wedge formula](../optimal-unemployment-insurance-in-a-matching-model/elasticity-wedge-measures-the-response-of-tightness.md) involves only labor supply and tightness as functions of the utility gain, so it holds with
$\Delta U^h$. The [total derivative of welfare](../optimal-replacement-rate-in-a-matching-model/total-derivative-of-welfare-along-the-equilibrium.md) and
[Fermat's theorem](../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-rule.md) give

$$0 = \partial SW/\partial\Delta U^h + (\partial SW/\partial\theta)\,\theta';$$

substituting the two derivatives and the wedge formula and dividing by $(1 - l)\,\phi\,w\,\varepsilon^m/\Delta U^h$, exactly as
in [the optimal replacement rate](../optimal-replacement-rate-in-a-matching-model/optimal-replacement-rate-is-baily-chetty-plus-a-correction.md), gives the formula.

## Depends on

- [The generic matching model with unemployment insurance](../optimal-unemployment-insurance-in-a-matching-model/generic-matching-model-with-unemployment-insurance.md)
- [The optimal replacement rate is the Baily–Chetty rate plus a correction](../optimal-replacement-rate-in-a-matching-model/optimal-replacement-rate-is-baily-chetty-plus-a-correction.md)

## Proof depends on

- [Partial derivatives of social welfare in the matching model](../welfare-effects-of-tightness-in-a-matching-model/partial-derivatives-of-social-welfare-in-the-matching-model.md)
- [The optimal replacement rate is the Baily–Chetty rate plus a correction](../optimal-replacement-rate-in-a-matching-model/optimal-replacement-rate-is-baily-chetty-plus-a-correction.md)
- [Total derivative of welfare along the equilibrium](../optimal-replacement-rate-in-a-matching-model/total-derivative-of-welfare-along-the-equilibrium.md)
- [Fermat's theorem](../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-rule.md)
- [The elasticity wedge measures the response of tightness to unemployment insurance](../optimal-unemployment-insurance-in-a-matching-model/elasticity-wedge-measures-the-response-of-tightness.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Sum rule for derivatives](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/sum-rule-for-derivatives.md)
- [Difference rule for derivatives](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/difference-rule-for-derivatives.md)
- [Derivative of the identity](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-the-identity.md)

## Sources

- Camille Landais, Pascal Michaillat and Emmanuel Saez, "A Macroeconomic Approach to Optimal Unemployment Insurance: Theory", *American Economic Journal: Economic Policy* 10(2) (2018), 152–181, <https://doi.org/10.1257/pol.20150088>, Section V.A, equation (32), the formula with home production, and footnote 8. The source invokes the envelope theorem for
  home production; this page computes $V'(c^u) = U'(c^h)$ from the first-order condition (32), with the continuity and differentiability of $h^s$,
  an interior optimum $h^s > 0$ and $c^h \in J$ stated as hypotheses.
  Source version: the authors' accepted version ("Article (Accepted version)", refereed), London School of Economics Research Online eprint 88304, <https://eprints.lse.ac.uk/88304/>; the section and equation locators above were read there.
