# The elasticity wedge is negative in the standard model

In the [standard matching model with surplus-sharing wages](../three-wage-mechanisms-in-a-matching-model/standard-matching-model-with-surplus-sharing-wages.md), let $\Delta U > 0$ and suppose that, for $\Delta U'$ near $\Delta U$, the
equilibrium tightness $\theta(\Delta U')$ exists and is differentiable at $\Delta U$, that $0 < \eta < 1$ at $\theta = \theta(\Delta U)$, and that the hypotheses of
[the elasticity wedge measures the response of tightness](../optimal-unemployment-insurance-in-a-matching-model/elasticity-wedge-measures-the-response-of-tightness.md) hold at $\Delta U$. Then

$$\frac{\Delta U}{\theta}\,\frac{d\theta}{d\Delta U} = \frac{1}{\eta}, \qquad 1 - \frac{\varepsilon^M}{\varepsilon^m} = -\frac{l}{1 - l}\,\frac{1 - \eta}{\eta}\,\frac{1 + \varepsilon^f}{\varepsilon^m},$$

which is negative when $\varepsilon^m > 0$ and $1 + \varepsilon^f > 0$.

Proof: since $1 + \tau = q/(q - \rho)$, $\tau/(1 + \tau) = \rho/q(\theta) = \rho\theta/f(\theta)$, so the equilibrium condition of the standard model reads

$$\rho\,\theta(\Delta U') = \frac{1 - \beta}{\beta}\,\Delta U'\,f(\theta(\Delta U'))$$

near $\Delta U$. Differentiating at $\Delta U$ by the
[product](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-rule-for-derivatives-in-a-normed-algebra.md) rule and the [chain rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
gives

$$\rho\theta' = \frac{1 - \beta}{\beta}\big(f + \Delta U\,f'\,\theta'\big).$$

With $\frac{1 - \beta}{\beta} = \frac{\rho\theta}{\Delta U\,f}$ and $\theta f' = (1 - \eta) f$, this is
$\rho\theta' = \rho\theta/\Delta U + \rho(1 - \eta)\,\theta'$, so $\eta\,\theta' = \theta/\Delta U$, the first formula. Substituting it into the elasticity wedge formula

$$\frac{\Delta U}{\theta}\frac{d\theta}{d\Delta U} = -\frac{1 - l}{l}\,\frac{1}{1 - \eta}\,\frac{\varepsilon^m}{1 + \varepsilon^f}\big(1 - \varepsilon^M/\varepsilon^m\big)$$

and solving for the wedge gives the second.

## Depends on

- [The standard matching model with surplus-sharing wages](../three-wage-mechanisms-in-a-matching-model/standard-matching-model-with-surplus-sharing-wages.md)
- [The elasticity wedge measures the response of tightness to unemployment insurance](../optimal-unemployment-insurance-in-a-matching-model/elasticity-wedge-measures-the-response-of-tightness.md)

## Proof depends on

- [The elasticity wedge measures the response of tightness to unemployment insurance](../optimal-unemployment-insurance-in-a-matching-model/elasticity-wedge-measures-the-response-of-tightness.md)
- [Product rule for derivatives in a normed algebra](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-rule-for-derivatives-in-a-normed-algebra.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)

## Sources

- Camille Landais, Pascal Michaillat and Emmanuel Saez, "A Macroeconomic Approach to Optimal Unemployment Insurance: Theory", *American Economic Journal: Economic Policy* 10(2) (2018), 152–181, <https://doi.org/10.1257/pol.20150088>, Section IV.A, equation (27), Proposition 4 and its proof. The page differentiates (27) in the form $\rho\theta = \frac{1-\beta}{\beta}\Delta U f(\theta)$;
  the sign conditions $\varepsilon^m > 0$, $1 + \varepsilon^f > 0$ and $0 < \eta < 1$ are stated as hypotheses.
  Source version: the authors' accepted version ("Article (Accepted version)", refereed), London School of Economics Research Online eprint 88304, <https://eprints.lse.ac.uk/88304/>; the section, proposition and equation locators above were read there.
