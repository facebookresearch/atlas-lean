# The elasticity wedge is positive in the job-rationing model

In the [job-rationing matching model](../three-wage-mechanisms-in-a-matching-model/job-rationing-matching-model.md), suppose that the equilibrium tightness $\theta(\cdot)$ is differentiable at $\Delta U$, with
employment $l(\Delta U') = l^d(\theta(\Delta U'), \omega)$ for $\Delta U'$ near $\Delta U$, that $\tau$ is differentiable at $\theta = \theta(\Delta U)$ and $0 < \eta < 1$ there, and that the
hypotheses of [the elasticity wedge measures the response of tightness](../optimal-unemployment-insurance-in-a-matching-model/elasticity-wedge-measures-the-response-of-tightness.md) hold at $\Delta U$. Let

$$K = \frac{\eta}{1 - \eta}\,\frac{\alpha}{1 - \alpha}\,\frac{\tau(\theta)}{1 + \varepsilon^f}$$

and suppose $1 + K \neq 0$. Then

$$1 - \frac{\varepsilon^M}{\varepsilon^m} = \frac{1}{1 + K},$$

which is positive when $1 + \varepsilon^f > 0$.

## Proof

Since $\tau(\theta) = \rho/(q(\theta) - \rho)$ and $q(\theta) = f(\theta)/\theta$, $\tau$ satisfies $\tau(\theta)\,(f(\theta) - \rho\theta) = \rho\theta$. Differentiating at $\theta$ by the
[product](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-rule-for-derivatives-in-a-normed-algebra.md), [difference](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/difference-rule-for-derivatives.md) and
[identity](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-the-identity.md) rules gives $\tau'\,(f - \rho\theta) + \tau\,(f' - \rho) = \rho$; with $f - \rho\theta = \rho\theta/\tau$ and $\theta f' = (1 - \eta) f$,
$f = \rho\theta(1 + \tau)/\tau$, this gives $\theta\tau'(\theta)/\tau(\theta) = \eta\,(1 + \tau(\theta))$. The map $x \mapsto x^{-\alpha/(1 - \alpha)}$ has derivative $-\frac{\alpha}{1 - \alpha}\,x^{-\alpha/(1 - \alpha) - 1}$ at $x = 1 + \tau(\theta) > 0$ by
[the derivative of a real power](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-real-power.md), so by the [chain rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md) and the
constant factor $(\omega/\alpha)^{-1/(1 - \alpha)}$, $\theta \mapsto l^d(\theta, \omega)$ has elasticity

$$-\frac{\alpha}{1 - \alpha}\,\frac{\theta\tau'}{1 + \tau} = -\frac{\alpha}{1 - \alpha}\,\eta\,\tau$$

at $\theta$. By the chain rule
again,

$$\varepsilon^M = \frac{\Delta U}{1 - l}\,\frac{dl}{d\Delta U} = -\frac{l}{1 - l}\,\frac{\alpha}{1 - \alpha}\,\eta\,\tau\,\frac{\Delta U}{\theta}\,\frac{d\theta}{d\Delta U}.$$

Substituting the elasticity wedge formula

$$\frac{\Delta U}{\theta}\frac{d\theta}{d\Delta U} = -\frac{1 - l}{l}\,\frac{1}{1 - \eta}\,\frac{\varepsilon^m - \varepsilon^M}{1 + \varepsilon^f}$$

gives $\varepsilon^M = K\,(\varepsilon^m - \varepsilon^M)$, so $(1 + K)\,\varepsilon^M = K\varepsilon^m$
and $1 - \varepsilon^M/\varepsilon^m = 1/(1 + K)$. When $1 + \varepsilon^f > 0$, $K > 0$ because $\tau > 0$, $0 < \eta < 1$ and $0 < \alpha < 1$.

## Depends on

- [The job-rationing matching model](../three-wage-mechanisms-in-a-matching-model/job-rationing-matching-model.md)
- [The elasticity wedge measures the response of tightness to unemployment insurance](../optimal-unemployment-insurance-in-a-matching-model/elasticity-wedge-measures-the-response-of-tightness.md)

## Proof depends on

- [The elasticity wedge measures the response of tightness to unemployment insurance](../optimal-unemployment-insurance-in-a-matching-model/elasticity-wedge-measures-the-response-of-tightness.md)
- [Derivative of a real power](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-real-power.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Product rule for derivatives in a normed algebra](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-rule-for-derivatives-in-a-normed-algebra.md)
- [Difference rule for derivatives](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/difference-rule-for-derivatives.md)
- [Derivative of the identity](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-the-identity.md)

## Sources

- Camille Landais, Pascal Michaillat and Emmanuel Saez, "A Macroeconomic Approach to Optimal Unemployment Insurance: Theory", *American Economic Journal: Economic Policy* 10(2) (2018), 152–181, <https://doi.org/10.1257/pol.20150088>, Section IV.C, equation (30), Proposition 6, formula (31), and its proof. The differentiability of $\tau$ and $1 + K \neq 0$ are stated
  as hypotheses.
  Source version: the authors' accepted version ("Article (Accepted version)", refereed), London School of Economics Research Online eprint 88304, <https://eprints.lse.ac.uk/88304/>; the section, proposition and equation locators above were read there.
