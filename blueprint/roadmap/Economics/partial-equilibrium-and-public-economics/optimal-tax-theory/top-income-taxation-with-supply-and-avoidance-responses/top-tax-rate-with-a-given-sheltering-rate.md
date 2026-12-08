# The top tax rate with a given sheltering rate

In the [top-bracket model with real and sheltering responses](top-bracket-model-with-real-and-sheltering-responses.md), with the set of
top-bracket taxpayers held fixed at measure one and the sheltering rate $t$ given, let $\tau^* \in (t, 1)$, let $y$ be differentiable at
$1 - \tau^*$ and $x$ differentiable at $\tau^* - t$, and let $z = y(1 - \tau^*) - x(\tau^* - t) > \bar z > 0$ with
$\partial z/\partial(1 - \tau) = y'(1 - \tau^*) + x'(\tau^* - t) > 0$. If $\tau^*$ is a local maximum of top-bracket revenue
$T(\tau) = \tau\,[y(1 - \tau) - x(\tau - t) - \bar z] + t\,x(\tau - t)$, then $\tau^* = \dfrac{1 + t\,a\,e_2}{1 + a\,e}$, where $a = z/(z - \bar z)$, the
elasticity of taxable income $e$ and the tax-avoidance elasticity $e_2 = s\,e$ are evaluated at $\tau^*$.

## Proof

Write $y'$ and $x'$ for $y'(1 - \tau^*)$ and $x'(\tau^* - t)$, so that $\partial z/\partial(1 - \tau) = y' + x'$ and $x' = s\,(y' + x')$. As in the
[revenue-maximizing top tax rate](revenue-maximizing-top-tax-rate.md), $\tau \mapsto y(1 - \tau)$ has derivative $-y'$ at $\tau^*$. The map
$\tau \mapsto \tau - t$ is the [difference](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/difference-rule-for-derivatives.md) of the [identity](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-the-identity.md) and the [constant function](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-constant-function.md) $t$, so it
has derivative $1$, and by the [chain rule for functions of one variable over a normed field](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md), here over $\mathbb{R}$,
$\tau \mapsto x(\tau - t)$ has derivative $x'$. By the difference rule (twice, the second time with the constant $\bar z$), the
[product rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-rule-for-derivatives-in-a-normed-algebra.md) (with the identity, and with the constant $t$, whose derivative is $0$) and the [sum rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/sum-rule-for-derivatives.md),

$$T'(\tau^*) = [z - \bar z] - \tau^*(y' + x') + t\,x' = [z - \bar z] - (\tau^* - t s)(y' + x').$$

Since $T$ has a local maximum at $\tau^*$ and
this derivative there, [Fermat's theorem](../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-rule.md) makes it $0$. With $y' + x' = e z/(1 - \tau^*)$ and $z > 0$, dividing by $z$
gives $1/a = e(\tau^* - t s)/(1 - \tau^*)$, so $1 - \tau^* = a\,e\,\tau^* - t\,a\,e_2$ and $\tau^*(1 + a\,e) = 1 + t\,a\,e_2$.

## Depends on

- [The top-bracket model with real and sheltering responses](top-bracket-model-with-real-and-sheltering-responses.md)

## Proof depends on

- [Fermat's theorem](../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-rule.md)
- [Derivative of the identity](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-the-identity.md)
- [Derivative of a constant function](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-constant-function.md)
- [Difference rule for derivatives](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/difference-rule-for-derivatives.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Product rule for derivatives in a normed algebra](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-rule-for-derivatives-in-a-normed-algebra.md)
- [Sum rule for derivatives](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/sum-rule-for-derivatives.md)
- [The revenue-maximizing top tax rate](revenue-maximizing-top-tax-rate.md)

## Sources

- Thomas Piketty, Emmanuel Saez and Stefanie Stantcheva, "Optimal Taxation of Top Labor Incomes: A Tale of Three Elasticities", *American Economic Journal: Economic Policy* 6(1) (2014), 230–271, <https://doi.org/10.1257/pol.6.1.230>, Section I.A, formula (4) ("Partial Optimum") and the first part of the proof of (5), which derives (4) from the first-order condition
  for $\tau$ in $T = \tau[z(1 - \tau, t) - \bar z] + t\,x(\tau - t)$, with a measure one of top-bracket earners.
