# Optimality of endpoint germination fractions

Let $0<s<1$ be the survival probability of a dormant seed and $Y\ge 0$ the random yield of a germinating seed, with $E[\log(1+Y)]<\infty$. For $H\in[0,1]$ let

$$\rho(H)=E[\log(HY+(1-H)s)],\qquad \log 0=-\infty.$$

The two tests for an endpoint to maximize $\rho$ over $[0,1]$ are as follows:

- Complete dormancy ($H=0$) is optimal if and only if $E[Y]\le s$, allowing $E[Y]=\infty$ in the test.
- Suppose $Y>0$ almost surely and $E[|\log Y|]<\infty$. Full germination ($H=1$) is optimal if and only if $sE[1/Y]\le 1$, allowing $E[1/Y]=\infty$ in the test.

Optimality here does not require uniqueness.

## Depends on

- [Seed-bank growth rate for an integrable log multiplier](../../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/bet-hedging-in-fluctuating-environments/cohen-bet-hedging/growth-rate.md)
- [Extended logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/extended-logarithm-as-an-order-isomorphism/an-order-preserving-bijection-including-the-endp.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Full germination test for positive yields with integrable log and reciprocal](../../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/bet-hedging-in-fluctuating-environments/cohen-bet-hedging/full-germination-optimal-iff.md)
- [Directional derivative of seed-bank growth](directional-derivative-of-seed-bank-growth.md)
- [Concavity of the logarithm of a positive affine function](../../../../Analysis/convex-analysis-and-variations/convex-functions/operations-preserving-convexity/concave-on-log-affine.md)
- [Integrals of convex functions are convex](../../../../Analysis/convex-analysis-and-variations/convex-functions/operations-preserving-convexity/integrals-of-convex-functions-are-convex.md)
- [Ordered slopes of adjacent chords](../../../../Analysis/convex-analysis-and-variations/convex-functions/secant-slopes-of-convex-functions/ordered-slopes-of-adjacent-chords.md)

## Sources

- P. H. Algoet and T. M. Cover, *Asymptotic Optimality and Asymptotic Equipartition Properties of Log-Optimum Investment*, Ann. Probab. 16 (1988), 876–898, §2, p. 881, (15)–(18) and Theorem 1, for returns $(Y,s)$ and the two pure allocations $(0,1)$ and $(1,0)$. <https://doi.org/10.1214/aop/1176991793>
- T. M. Cover, *An Algorithm for Maximizing Expected Log Investment Return*, IEEE Trans. Inform. Theory 30 (1984), 369–373, §I, (1.1)–(1.2), and §III, p. 371, (3.1)–(3.2), the score test for an unused allocation. <https://doi.org/10.1109/TIT.1984.1056869>
