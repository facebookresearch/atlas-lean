# Aghion–Dewatripont–Rey renegotiation design

A contract that fixes a default trade and hands all renegotiation bargaining power to one party can restore first-best specific investments under selfish investment, even though states and investments are unverifiable.

**Setting.** Use the [hold-up model](holdup-investment-renegotiation-model.md) with quantity $x\in X=[0,\bar x]$, selfish investments, buyer value $v(x,\beta,\omega)$ and seller cost $c(x,\sigma,\omega)$, continuous and differentiable with $v_{x\beta}\ge0$; expected payoffs are strictly concave in own investment. Let $(\beta^*,\sigma^*)$ be first best with efficient trade $x^*(\omega)$. The contract specifies a default $(\bar x,\bar p)$ and a renegotiation procedure, enforced by financial hostages, in which the seller makes a take-it-or-leave-it offer.

**Theorem (Aghion, Dewatripont and Rey 1994).** There is a default quantity $\bar x\in[\min_\omega x^*(\omega),\max_\omega x^*(\omega)]$ such that

$$
\mathbb{E}\big[v_\beta(\bar x,\beta^*,\omega)\big]=\mathbb{E}\big[v_\beta(x^*(\omega),\beta^*,\omega)\big],
$$

and with this default the investment pair $(\beta^*,\sigma^*)$ and efficient trade are an equilibrium outcome.

## Expansion

- With all bargaining power, the seller is residual claimant of ex post surplus, so its investment is first best.
- The buyer receives exactly its default payoff, so its marginal return is $\mathbb{E}[v_\beta(\bar x,\beta,\omega)]$.
- Choose $\bar x$ by the intermediate value theorem using $v_{x\beta}\ge0$, and use concavity to confirm optimality of $\beta^*$.

## Depends on

- [Hold-up model with specific investment and renegotiation](holdup-investment-renegotiation-model.md)

## Proof depends on

- [Hold-up model with specific investment and renegotiation](holdup-investment-renegotiation-model.md)
- [Hart–Moore incomplete contracts and renegotiation](hart-moore-incomplete-renegotiation.md)

## Sources

- [Aghion, Dewatripont and Rey (1994), Renegotiation Design with Unverifiable Information, Econometrica 62, 257](https://doi.org/10.2307/2951613)
