# The optimal replacement rate is the Baily–Chetty rate plus a correction

In the [generic matching model with unemployment insurance](../optimal-unemployment-insurance-in-a-matching-model/generic-matching-model-with-unemployment-insurance.md), let $\Delta U^*$ be a utility gain from work and $\theta^* = \theta(\Delta U^*)$ the equilibrium tightness. Suppose that

1. the map $\Delta U \mapsto SW(\theta(\Delta U), \Delta U)$ is defined on an open interval containing $\Delta U^*$ and attains its maximum at $\Delta U^*$;
2. the hypotheses of [the partial derivatives of social welfare](../welfare-effects-of-tightness-in-a-matching-model/partial-derivatives-of-social-welfare-in-the-matching-model.md) hold at $(\theta^*, \Delta U^*)$, and $SW$ has a Fréchet derivative at
   $(\theta^*, \Delta U^*)$;
3. the hypotheses of [the elasticity wedge measures the response of tightness](../optimal-unemployment-insurance-in-a-matching-model/elasticity-wedge-measures-the-response-of-tightness.md) hold at $\Delta U^*$: $f$, the effort supply and
   $\theta(\cdot)$ are differentiable, $0 < l < 1$, $\eta < 1$, $1 + \varepsilon^f \neq 0$ and $\varepsilon^m \neq 0$.

Then, at the allocation indexed by $(\theta^*, \Delta U^*)$,

$$R = \frac{l}{\varepsilon^m}\,\frac{\Delta U}{w}\Big[\frac{1}{U'(c^e)} - \frac{1}{U'(c^u)}\Big] + \Big[1 - \frac{\varepsilon^M}{\varepsilon^m}\Big]\frac{1}{1 + \varepsilon^f}\Big[\frac{\Delta U}{\phi\,w} + (1 + \varepsilon^f)\,R - \frac{\eta}{1 - \eta}\,\tau(\theta)\Big].$$

The first term is the Baily–Chetty replacement rate; the second is the elasticity wedge times the [efficiency term](../welfare-effects-of-tightness-in-a-matching-model/efficiency-term-of-a-feasible-allocation.md)
divided by $1 + \varepsilon^f$.

## Proof

By [the total derivative of welfare along the equilibrium](total-derivative-of-welfare-along-the-equilibrium.md), the map in hypothesis 1 is
differentiable at $\Delta U^*$ with derivative

$$\partial SW/\partial\Delta U + (\partial SW/\partial\theta)\,\theta'(\Delta U^*);$$

by [Fermat's theorem](../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-rule.md), this
derivative is $0$. By the partial derivatives of social welfare,

$$\frac{\partial SW}{\partial\Delta U} = (1 - l)\,\phi\Big[\frac{w}{\Delta U}\,\varepsilon^m R - l\Big(\frac{1}{U'(c^e)} - \frac{1}{U'(c^u)}\Big)\Big], \qquad
\frac{\partial SW}{\partial\theta} = \frac{l}{\theta}\,(1 - \eta)\,\phi\,w\,E,$$

where $E$ is the efficiency term, and by the elasticity wedge page,

$$\theta'(\Delta U^*) = -\frac{\theta}{\Delta U}\,\frac{1 - l}{l}\,\frac{1}{1 - \eta}\,\frac{\varepsilon^m}{1 + \varepsilon^f}\big(1 - \varepsilon^M/\varepsilon^m\big)$$

(here $\Delta U > 0$ because $c^u < c^e$ and $U$ is
strictly increasing). Hence

$$(\partial SW/\partial\theta)\,\theta' = -(1 - l)\,\phi\,\frac{w}{\Delta U}\,\varepsilon^m\,E\,\frac{1 - \varepsilon^M/\varepsilon^m}{1 + \varepsilon^f}.$$

Setting the sum to $0$ and dividing by
$(1 - l)\,\phi\,w\,\varepsilon^m/\Delta U \neq 0$ gives

$$R - \frac{l}{\varepsilon^m}\frac{\Delta U}{w}\big(\frac{1}{U'(c^e)} - \frac{1}{U'(c^u)}\big) - \big(1 - \frac{\varepsilon^M}{\varepsilon^m}\big)\frac{E}{1 + \varepsilon^f} = 0,$$

which is the formula.

## Depends on

- [The generic matching model with unemployment insurance](../optimal-unemployment-insurance-in-a-matching-model/generic-matching-model-with-unemployment-insurance.md)
- [Partial derivatives of social welfare in the matching model](../welfare-effects-of-tightness-in-a-matching-model/partial-derivatives-of-social-welfare-in-the-matching-model.md)
- [The elasticity wedge measures the response of tightness to unemployment insurance](../optimal-unemployment-insurance-in-a-matching-model/elasticity-wedge-measures-the-response-of-tightness.md)
- [The efficiency term of a feasible allocation](../welfare-effects-of-tightness-in-a-matching-model/efficiency-term-of-a-feasible-allocation.md)

## Proof depends on

- [Total derivative of welfare along the equilibrium](total-derivative-of-welfare-along-the-equilibrium.md)
- [Fermat's theorem](../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-rule.md)
- [Partial derivatives of social welfare in the matching model](../welfare-effects-of-tightness-in-a-matching-model/partial-derivatives-of-social-welfare-in-the-matching-model.md)
- [The elasticity wedge measures the response of tightness to unemployment insurance](../optimal-unemployment-insurance-in-a-matching-model/elasticity-wedge-measures-the-response-of-tightness.md)

## Sources

- Camille Landais, Pascal Michaillat and Emmanuel Saez, "A Macroeconomic Approach to Optimal Unemployment Insurance: Theory", *American Economic Journal: Economic Policy* 10(2) (2018), 152–181, <https://doi.org/10.1257/pol.20150088>, Section III, Proposition 3, formula (23), and its proof. The source characterizes the optimum by the first-order condition
  of the government's problem; this page states the conclusion at a maximum of welfare along the equilibrium, with the
  differentiability conditions above as hypotheses.
  Source version: the authors' accepted version ("Article (Accepted version)", refereed), London School of Economics Research Online eprint 88304, <https://eprints.lse.ac.uk/88304/>; the section, proposition and equation locators above were read there.
