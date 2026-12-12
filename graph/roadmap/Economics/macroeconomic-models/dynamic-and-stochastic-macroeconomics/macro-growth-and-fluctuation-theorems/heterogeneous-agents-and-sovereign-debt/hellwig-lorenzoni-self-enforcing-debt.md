# Hellwig-Lorenzoni self-enforcing debt equals bubbles

When default excludes an agent from borrowing but not from saving, self-enforcing debt limits are exactly those that let agents roll debt over, so positive debt is sustainable precisely when interest rates are low enough for rational bubbles to exist.

**Setting.** Take the [Limited-commitment risk-sharing economy](limited-commitment-risk-sharing-economy.md) but change the default penalty: a defaulting agent loses access to borrowing while keeping access to saving in Arrow securities priced at $q(s^t,s_{t+1})>0$. Agents face debt limits $a_i(s^{t+1})\ge-D_i(s^{t+1})$ with $D_i\ge0$; limits are self-enforcing if they are the loosest limits under which no agent ever prefers default.

**Theorem (Hellwig and Lorenzoni 2009).**

1. Self-enforcing limits are the value process of a zero-dividend asset, a [rational bubble](../olg-bubbles-and-dynamic-efficiency/rational-bubble.md): at every history,

    $$
    D_i(s^t)=\sum_{s_{t+1}}q(s^t,s_{t+1})\,D_i(s^{t+1}),
    $$

2. If the present value of aggregate endowment at equilibrium prices is finite, every self-enforcing limit is zero, as in [Bulow and Rogoff](bulow-rogoff-no-reputation-debt.md).
3. Infinite present value of aggregate endowment is a necessary condition under the no-bubble hypothesis of part 2, not an existence criterion by itself. For sufficiency, specify a positive rollover process satisfying the model's affordability and admissibility conditions and show that it can decentralize the proposed equilibrium.

## Expansion

- An agent at its limit can default and replicate continued borrowing by saving; indifference holds iff the limit can be rolled over at market prices, giving the pricing recursion.
- A zero-dividend asset can have positive value only with infinite present value of aggregate endowment, by the no-bubble argument.
- Construct low-interest equilibria in which agents' debt limits are a common bubble component.

## Depends on

- [Rational bubble](../olg-bubbles-and-dynamic-efficiency/rational-bubble.md)
- [Limited-commitment risk-sharing economy](limited-commitment-risk-sharing-economy.md)
- [Bulow-Rogoff impossibility of reputational debt](bulow-rogoff-no-reputation-debt.md)

## Proof depends on

- [Rational bubble](../olg-bubbles-and-dynamic-efficiency/rational-bubble.md)
- [Bulow-Rogoff impossibility of reputational debt](bulow-rogoff-no-reputation-debt.md)

## Sources

Original paper: Christian Hellwig and Guido Lorenzoni (2009), Bubbles and self-enforcing debt, Econometrica 77(4), 1137-1164. Working-paper version of the same paper:

- [Hellwig and Lorenzoni (2006), Bubbles and Self-Enforcing Debt, NBER working paper](https://doi.org/10.3386/w12614)
