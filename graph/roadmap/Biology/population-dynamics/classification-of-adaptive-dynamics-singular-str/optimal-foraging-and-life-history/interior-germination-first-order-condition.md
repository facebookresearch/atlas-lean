# First-order condition for an interior germination fraction

Let $Y$ be a nonnegative real random yield with $E[\log(1+Y)]<\infty$ and let $0<s<1$ be the survival probability of a dormant seed. For each germination fraction $h\in[0,1]$, put $M_h=hY+(1-h)s$ and $\rho(h)=E[\log M_h]$, with $\log 0=-\infty$.

A fraction $0<H<1$ maximizes $\rho$ over $[0,1]$ if and only if

$$E\!\left[\frac{Y-s}{HY+(1-H)s}\right]=0.$$

In terms of the two yields relative to the seed-bank multiplier, the same condition is

$$E\!\left[\frac{Y}{M_H}\right]=E\!\left[\frac{s}{M_H}\right]=1.$$

## Depends on

- [Seed-bank growth rate for an integrable log multiplier](../../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/bet-hedging-in-fluctuating-environments/cohen-bet-hedging/growth-rate.md)
- [Extended logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/extended-logarithm-as-an-order-isomorphism/an-order-preserving-bijection-including-the-endp.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Directional derivative of seed-bank growth](directional-derivative-of-seed-bank-growth.md)
- [Concavity of the logarithm of a positive affine function](../../../../Analysis/convex-analysis-and-variations/convex-functions/operations-preserving-convexity/concave-on-log-affine.md)
- [Integrals of convex functions are convex](../../../../Analysis/convex-analysis-and-variations/convex-functions/operations-preserving-convexity/integrals-of-convex-functions-are-convex.md)
- [Ordered slopes of adjacent chords](../../../../Analysis/convex-analysis-and-variations/convex-functions/secant-slopes-of-convex-functions/ordered-slopes-of-adjacent-chords.md)

## Sources

- T. M. Cover, *An Algorithm for Maximizing Expected Log Investment Return*, IEEE Trans. Inform. Theory 30 (1984), 369–373, §I, (1.1)–(1.2), and §III, p. 371, (3.1)–(3.2), the two active-coordinate equations for returns $(Y,s)$ and weights $(H,1-H)$, also written here in difference form. <https://doi.org/10.1109/TIT.1984.1056869>
- P. H. Algoet and T. M. Cover, *Asymptotic Optimality and Asymptotic Equipartition Properties of Log-Optimum Investment*, Ann. Probab. 16 (1988), 876–898, §2, p. 881, Theorem 1 and (15)–(19), the optimality test and its directional derivative form. <https://doi.org/10.1214/aop/1176991793>
