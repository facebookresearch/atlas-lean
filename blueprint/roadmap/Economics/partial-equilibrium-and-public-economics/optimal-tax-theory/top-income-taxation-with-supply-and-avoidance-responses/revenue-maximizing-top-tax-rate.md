# The revenue-maximizing top tax rate

In the [top-bracket model with real and sheltering responses](top-bracket-model-with-real-and-sheltering-responses.md), with real
responses only and the set of top-bracket taxpayers held fixed at measure one, as the source normalizes it, let their average
earnings $z(1 - \tau)$ be differentiable at $1 - \tau^*$, where $\tau^* \in (0, 1)$, with
$z(1 - \tau^*) > \bar z > 0$. If $\tau^*$ is a local maximum of top-bracket revenue $R(\tau) = \tau\,[z(1 - \tau) - \bar z]$, then
$\tau^* = 1/(1 + a\,e_1)$, where the Pareto parameter $a = z/(z - \bar z)$ and the labor supply elasticity
$e_1 = \frac{1 - \tau}{z} \frac{dz}{d(1 - \tau)}$ are evaluated at $\tau^*$.

## Proof

Write $z$ and $z'$ for $z(1 - \tau^*)$ and its derivative at $1 - \tau^*$. The map $\tau \mapsto 1 - \tau$ is the
[difference](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/difference-rule-for-derivatives.md) of the [constant function](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-constant-function.md) $1$ and the [identity](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-the-identity.md), so it has derivative $0 - 1 = -1$.
By the [chain rule for functions of one variable over a normed field](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md), here over $\mathbb{R}$, $\tau \mapsto z(1 - \tau)$
has derivative $-z'$ at $\tau^*$, and by the difference rule with the constant $\bar z$ so does $\tau \mapsto z(1 - \tau) - \bar z$. By the
[product rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-rule-for-derivatives-in-a-normed-algebra.md) with the identity, $R'(\tau^*) = [z - \bar z] - \tau^* z'$. Since $R$ has a local maximum at $\tau^*$ and
the derivative $R'(\tau^*)$ there, [Fermat's theorem](../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-rule.md) gives $R'(\tau^*) = 0$. Since $z' = e_1 z/(1 - \tau^*)$ and $z > 0$,
dividing $z - \bar z = \tau^* e_1 z/(1 - \tau^*)$ by $z$ gives $1/a = \tau^* e_1/(1 - \tau^*)$, that is $1 - \tau^* = a\,e_1 \tau^*$, so $\tau^*(1 + a\,e_1) = 1$.

## Depends on

- [The top-bracket model with real and sheltering responses](top-bracket-model-with-real-and-sheltering-responses.md)

## Proof depends on

- [Fermat's theorem](../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-rule.md)
- [Derivative of the identity](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-the-identity.md)
- [Derivative of a constant function](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-constant-function.md)
- [Difference rule for derivatives](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/difference-rule-for-derivatives.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Product rule for derivatives in a normed algebra](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-rule-for-derivatives-in-a-normed-algebra.md)

## Sources

- Thomas Piketty, Emmanuel Saez and Stefanie Stantcheva, "Optimal Taxation of Top Labor Incomes: A Tale of Three Elasticities", *American Economic Journal: Economic Policy* 6(1) (2014), 230–271, <https://doi.org/10.1257/pol.6.1.230>, Section I.A, formula (2) and the first-order-condition proof after it. The source reaches revenue maximization by giving the
  top bracket a zero average social marginal welfare weight; this page states the revenue problem directly. Like the source, it treats the
  top-bracket population as a fixed set of measure one, so $z(1 - \tau)$ is the aggregate response of that set; a population whose membership
  changes with $\tau$ is not covered.
