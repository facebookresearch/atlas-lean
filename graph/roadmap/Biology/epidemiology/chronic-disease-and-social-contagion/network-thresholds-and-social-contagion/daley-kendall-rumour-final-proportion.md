# Daley–Kendall stochastic rumour model and the 0.203 law

In the Daley–Kendall rumour model, where spreaders stop spreading on meeting other spreaders or stiflers, the fraction of the population that never hears the rumour converges to $\theta\approx 0.203$, the root of $\theta=e^{-2(1-\theta)}$, independently of the contact rate.

Let a closed population of size $n$ consist of ignorants $X$, spreaders $Y$ and stiflers $Z$, initially $X(0)=n-1$, $Y(0)=1$, $Z(0)=0$. Pairs meet at a common rate; a spreader meeting an ignorant converts it to a spreader, and a spreader meeting a spreader or a stifler becomes a stifler (both spreaders in a spreader-spreader meeting). Let $\theta\in(0,1)$ be the unique root in $(0,1)$ of the equation below.

**Theorem (Daley and Kendall, 1965).** Under the hypotheses above, the final proportion of ignorants satisfies $X(\infty)/n\to\theta$ in probability as $n\to\infty$, where

$$
\theta=e^{-2(1-\theta)},\qquad\theta\approx 0.2032 .
$$

The limit does not depend on the meeting rate, and in contrast with the general epidemic there is no threshold: the rumour always reaches a positive fraction of the population in the large-$n$ limit.

## Depends on

None.

## Proof depends on

- [Kurtz's law of large numbers for the stochastic SIR epidemic](../../stochastic-epidemic-models/stochastic-sir-epidemic-and-its-law-of-large-num/tendsto-measure-deviation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Markov chain for ignorants, spreaders and stiflers and its deterministic limit.
2. First integral of the limiting equations relating spreaders to ignorants.
3. Final-state equation and convergence of the final ignorant fraction.

## Sources

- [D. J. Daley and D. G. Kendall, *Stochastic Rumours*, IMA Journal of Applied Mathematics 1 (1965), 42-55](https://doi.org/10.1093/imamat/1.1.42)
