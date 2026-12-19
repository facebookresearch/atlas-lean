# Goltsman–Hörner–Pavlov–Squintani mediation and arbitration

In the uniform-quadratic cheap-talk model, an optimal mediator and optimal unmediated negotiation achieve the same receiver payoff, weakly above one-shot talk, with equality exactly at $b=1/(2N^2)$ for integers $N\ge2$, while a committed arbitrator does strictly better.

**Setting.** $\theta\sim U[0,1]$, $u^R=-(y-\theta)^2$, $u^S=-(y-\theta-b)^2$ with $0<b<\tfrac12$. Mediation: a non-strategic mediator receives the sender's report and recommends an action, which the receiver is free to choose. Negotiation: multiple rounds of unmediated talk. Arbitration: an arbitrator commits to a possibly random map from reports to actions.

**Theorem (Goltsman, Hörner, Pavlov and Squintani 2009).** The receiver's optimal ex ante payoffs satisfy

$$
V^{\mathrm{CS}}\le V^{\mathrm{med}}=V^{\mathrm{neg}}=-\frac{b(1-b)}{3}<-b^2\Big(1-\frac{4b}{3}\Big)=V^{\mathrm{arb}},
$$

where $V^{\mathrm{CS}}$ is the best one-round Crawford–Sobel payoff. The last inequality is $(2b-1)^2>0$.

## Expansion

- Mediation: by the revelation principle, optimize over incentive-compatible recommendation rules subject to the receiver's obedience, solving a constrained program with an explicit maximizer.
- Negotiation: construct a multistage conversation with jointly controlled lotteries replicating the optimal mediated outcome.
- Arbitration: the optimal committed rule is the threshold delegation set $[0,1-b]$, with loss $b^2(1-2b)+\int_{-b}^{b}u^2\,du$.

## Depends on

- [Sender–receiver cheap-talk game](sender-receiver-cheap-talk-game.md)

## Proof depends on

- [Sender–receiver cheap-talk game](sender-receiver-cheap-talk-game.md)
- [Krishna–Morgan multistage conversation](krishna-morgan-long-cheap-talk.md)

## Sources

- [Goltsman, M., Hörner, J., Pavlov, G. and Squintani, F. (2009). Mediation, arbitration and negotiation. Journal of Economic Theory 144, 1397–1420](https://doi.org/10.1016/j.jet.2008.08.010)
