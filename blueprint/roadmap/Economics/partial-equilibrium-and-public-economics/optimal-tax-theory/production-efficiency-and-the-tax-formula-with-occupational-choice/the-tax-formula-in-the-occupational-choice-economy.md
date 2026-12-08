# The tax formula in the occupational choice economy

In the [occupational choice economy](../occupational-choice-economy/occupational-choice-economy.md), let $q^*$ be an after-tax price vector, $\kappa$ a real number and $k$ a price component.
Write $q^*(s)$ for $q^*$ with its $k$th component replaced by $s$. Suppose that $s \mapsto V(q^*(s))$ and $s \mapsto X(q^*(s))$ are differentiable at
$s = q^*_k$, with derivatives $\partial V/\partial q_k$ and $\partial X/\partial q_k$; that $g$ is (Fréchet) differentiable at $X(q^*) + E$, with gradient the producer price
vector $p = Dg(X(q^*) + E)$; and that the first-order condition of the Lagrangian $V(q) - \kappa\, g(X(q) + E)$ with respect to $q_k$ holds at $q^*$:

$$\frac{\partial V}{\partial q_k} = \kappa\,\frac{d}{ds}\, g\big(X(q^*(s)) + E\big)\Big|_{s = q^*_k}.$$

Then

$$\frac{\partial V}{\partial q_k} = \kappa \sum_j p_j\,\frac{\partial X_j}{\partial q_k}.$$

Proof: the map $s \mapsto X(q^*(s)) + E$ has derivative $\partial X/\partial q_k$ at $q^*_k$, by the [sum rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/sum-rule-for-derivatives.md)
with the [constant](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-constant-function.md) $E$. By the [chain rule along a curve](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-along-a-curve.md),
$s \mapsto g(X(q^*(s)) + E)$ has derivative

$$Dg(X(q^*) + E)\,(\partial X/\partial q_k) = \sum_j p_j\,\partial X_j/\partial q_k$$

there; substituting into the first-order
condition gives the formula.

## Depends on

- [The occupational choice economy](../occupational-choice-economy/occupational-choice-economy.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Chain rule along a curve](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-along-a-curve.md)
- [Sum rule for derivatives](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/sum-rule-for-derivatives.md)
- [Derivative of a constant function](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-constant-function.md)

## Sources

- Emmanuel Saez, "Direct or indirect tax instruments for redistribution: short-run versus long-run", *Journal of Public Economics* 88(3–4) (2004), 503–518, <https://doi.org/10.1016/S0047-2727(02)00222-0>, Section 3.2.2, Proposition 2, equation (5) and its proof. This page states a restricted version: the differentiability of
  $V$ and $X$, which the source derives from Assumption 1 in its Lemma 1, and the first-order condition of the Lagrangian with multiplier
  $\kappa$, which the source takes at the optimum, are hypotheses here.
