# Santos-Woodford no bubbles under finite aggregate wealth

In general sequential-market economies with possibly incomplete markets and borrowing limits, assets in positive net supply cannot carry bubbles when the present value of aggregate endowment is finite, so bubbles require infinite aggregate wealth.

**Setting.** An infinite-horizon economy on an event tree with finitely many successors per node has finitely or countably many agents, each with monotone preferences, finite-dimensional consumption at each node and portfolio constraints of the Santos-Woodford type (including borrowing limits and incomplete markets). Assets have nonnegative dividends. An equilibrium is supported by a strictly positive state-price process $\pi$ that prices all assets as in the [Rational bubble](rational-bubble.md) definition and at which each agent's optimal plan is affordable. Let $e(s^t)$ be the value of aggregate endowment at node $s^t$.

**Theorem (Santos and Woodford 1997).** If

$$
\sum_{t\ge0}\sum_{s^t}\pi(s^t)\,e(s^t)<\infty,
$$

then every asset in strictly positive net supply has zero bubble at every node, and fiat money (zero dividends, positive supply) has zero value.

## Expansion

- The bubble component satisfies $\pi_t b_t=\mathbb{E}_t[\pi_{t+1}b_{t+1}]$, so the present value of the aggregate bubble held is constant over time.
- Finite present value of endowment bounds the present value of every agent's consumption and wealth, forcing the date-$T$ value of agents' holdings to vanish as $T\to\infty$.
- Positive net supply means agents collectively hold the bubble, contradicting vanishing wealth unless the bubble is zero.

## Depends on

- [Rational bubble](rational-bubble.md)

## Proof depends on

- [Rational bubble](rational-bubble.md)

## Sources

- [Santos and Woodford (1997), Rational Asset Pricing Bubbles, Econometrica 65(1), 19-57](https://doi.org/10.2307/2171812)
