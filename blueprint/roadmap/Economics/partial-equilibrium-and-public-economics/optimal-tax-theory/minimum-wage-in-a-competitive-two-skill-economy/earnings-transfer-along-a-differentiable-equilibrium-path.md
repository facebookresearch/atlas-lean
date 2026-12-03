# Earnings transfer along a differentiable equilibrium path

Let $F$ be a production function defined on the cone $(0, \infty)^2$ of input pairs that has constant returns, $F(t h) = t F(h)$ for every
$t > 0$ and every $h$ in the cone, and is differentiable at every point of an open set $U \subseteq (0, \infty)^2$. Let $s \mapsto (h_1(s), h_2(s), w_1(s), w_2(s))$ be differentiable on an open interval $I$,
with $(h_1(s), h_2(s)) \in U$ and $w_i(s) = \partial F/\partial h_i(h_1(s), h_2(s))$ for $i = 1, 2$ and every $s \in I$: the path of equilibrium wage and employment pairs of the
[competitive two-skill economy with occupation choice](competitive-two-skill-economy-with-occupation-choice.md) as the minimum wage $s$ varies over $I$, which satisfies the competitive first-order conditions and is assumed differentiable, as in the source. Then
$h_1(s)\,w_1'(s) + h_2(s)\,w_2'(s) = 0$ for every $s \in I$: along the path, a wage gain to one skill group is paid for entirely by a wage loss
to the other.

## Proof

By [product exhaustion](../../../producer-theory/product-exhaustion-theorem/dot-product-eq-mul-of-competitive-paymen.md) at output price $1$, $w_1(s) h_1(s) + w_2(s) h_2(s) = F(h_1(s), h_2(s))$ for every $s$, so the two sides
are the same function of $s$ and, by [uniqueness of the derivative](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/uniqueness-of-the-derivative.md), have the same derivative. By the
[product rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-rule-for-derivatives-in-a-normed-algebra.md) and the [sum rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/sum-rule-for-derivatives.md) the left side has
derivative $\sum_i \big(w_i'(s) h_i(s) + w_i(s) h_i'(s)\big)$, and by the [chain rule along a curve](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-along-a-curve.md) the right side
has derivative $\sum_i \partial F/\partial h_i(h(s))\,h_i'(s) = \sum_i w_i(s) h_i'(s)$. Hence $\sum_i h_i(s) w_i'(s) = 0$.

## Depends on

- [The competitive two-skill economy with occupation choice](competitive-two-skill-economy-with-occupation-choice.md)

## Proof depends on

- [Competitive factor payments exhaust the value of output](../../../producer-theory/product-exhaustion-theorem/dot-product-eq-mul-of-competitive-paymen.md)
- [Uniqueness of the derivative](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/uniqueness-of-the-derivative.md)
- [Product rule for derivatives in a normed algebra](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-rule-for-derivatives-in-a-normed-algebra.md)
- [Sum rule for derivatives](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/sum-rule-for-derivatives.md)
- [Chain rule along a curve](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-along-a-curve.md)

## Sources

- David Lee and Emmanuel Saez, "Optimal minimum wage policy in competitive labor markets", *Journal of Public Economics* 96(9–10) (2012), 739–749, <https://doi.org/10.1016/j.jpubeco.2012.06.001>, Section 3, equation (6) and its derivation from $\Pi = F(h_1, h_2) - w_1 h_1 - w_2 h_2$, the first-order conditions (1) and the
  zero-profit condition. The source differentiates along the change caused by a small minimum wage; this page states the step along that path, assumed differentiable.
