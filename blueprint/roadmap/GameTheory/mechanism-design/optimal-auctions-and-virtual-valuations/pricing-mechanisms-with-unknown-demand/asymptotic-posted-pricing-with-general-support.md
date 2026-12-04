# Posted pricing is asymptotically optimal with known demand, general support

In the model of [selling units to buyers with unit demand](selling-units-to-buyers-with-unit-demand.md) with valuations drawn independently from a known $F$ on $[0, \bar v)$, $\bar v = \infty$ allowed, with a positive continuous density and a finite mean, assumed here, and purchases of $0$ or $1/n$ units, let $D(p) = 1 - F(p)$, let $R(X) = D^{-1}(X)\,X$ for $X \in (0, 1]$ and $R(0) = 0$, and let $C : [0, 1] \to \mathbb{R}$ be continuous. Let $p^*$ be a maximizer of $p\,D(p) - C(D(p))$ on $[0, \bar v)$, assumed here to exist, with $\pi^*$ its value and $X^* = D(p^*)$, and suppose that for some $\gamma \ge 0$, $X^* \in \arg\max_{X \in [0,1]} [R(X) - \gamma X]$ and $X^* \in \arg\max_{X \in [0,1]} [\gamma X - C(X)]$. Then the expected profit of every interim mechanism is at most $\pi^*$ for every $n$, while, with the valuations the first $n$ terms of an i.i.d. sequence, the profit from posting $p^*$ converges to $\pi^*$ almost surely. The [bounded-support version](posted-pricing-is-asymptotically-optimal-with-known-demand.md) is the special case of a bounded interval on whose closure the density is continuous and positive.

## Depends on

- [Selling units to buyers with unit demand](selling-units-to-buyers-with-unit-demand.md)

## Proof depends on

- [Posted pricing is asymptotically optimal with known demand](posted-pricing-is-asymptotically-optimal-with-known-demand.md)
- [With constant marginal cost a posted price is optimal, general support](posted-price-optimality-with-general-support.md)

## Expansion

The proof of the bounded-support version applies once the [general-support posted-price result](posted-price-optimality-with-general-support.md) is available, with $D$ a continuous decreasing bijection from $[0, \bar v)$ onto $(0, 1]$ and the convention $R(0) = 0$, which is the limit of $R$ at $0$ under the finite mean.

## Sources

- Ilya Segal, "Optimal Pricing Mechanisms with Unknown Demand", American Economic Review 93(3) (2003), 509–529, doi:10.1257/000282803322156963 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/pricing.pdf), Section II.C, Proposition 3 and condition (6) (pp. 515–516).
