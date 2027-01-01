# Directional derivative of seed-bank growth

Let $Y$ be a nonnegative real random variable with $E[\log(1+Y)]<\infty$, and let $0<s<1$ be the survival probability of a dormant seed. For a germination fraction $H\in[0,1]$, write

$$M_H=HY+(1-H)s,\qquad \rho(H)=E[\log M_H],\qquad \log 0=-\infty.$$

Fix $H$ with $M_H>0$ almost surely and $E[|\log M_H|]<\infty$. For every target fraction $K\in[0,1]$, the right derivative along the segment from $H$ to $K$ is

$$\lim_{t\downarrow 0}\frac{\rho((1-t)H+tK)-\rho(H)}{t}=E\!\left[\frac{M_K}{M_H}\right]-1.$$

The expectation of the nonnegative ratio can be infinite. At the two endpoints, in the usual orientation of increasing $H$, the formula reads

$$\rho'(0^+)=E[Y]/s-1,\qquad \rho'(1^-)=1-sE[1/Y].$$

The formula at $1$ is stated here for $Y>0$ almost surely and $E[|\log Y|]<\infty$. It includes the case $E[1/Y]=\infty$, in which the left derivative is $-\infty$.

## Depends on

- [Seed-bank growth rate for an integrable log multiplier](../../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/bet-hedging-in-fluctuating-environments/cohen-bet-hedging/growth-rate.md)
- [Extended logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/extended-logarithm-as-an-order-isomorphism/an-order-preserving-bijection-including-the-endp.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Concavity of the logarithm of a positive affine function](../../../../Analysis/convex-analysis-and-variations/convex-functions/operations-preserving-convexity/concave-on-log-affine.md)
- [Ordered slopes of adjacent chords](../../../../Analysis/convex-analysis-and-variations/convex-functions/secant-slopes-of-convex-functions/ordered-slopes-of-adjacent-chords.md)
- [Two-sided bound for $\log(1-t)$](../../../../Analysis/inequalities/logarithmic-inequalities/elementary-bounds-for-exponentials-and-logarithm/log-one-sub-bounds.md)
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)

## Sources

- P. H. Algoet and T. M. Cover, *Asymptotic Optimality and Asymptotic Equipartition Properties of Log-Optimum Investment*, Ann. Probab. 16 (1988), 876–898, §2, pp. 880–881, (13)–(14) and the proof of Theorem 1, (19), with returns $(Y,s)$ and weights $(H,1-H)$ moving toward $(K,1-K)$. <https://doi.org/10.1214/aop/1176991793>
- For the seed-bank objective only: W. S. Cuello, J. R. Gremer, P. C. Trimmer, A. Sih and S. J. Schreiber, *Predicting evolutionarily stable strategies from functional responses of Sonoran Desert annuals to precipitation*, Proc. R. Soc. B 286 (2019), 20182613, §2, (2.2), the low-density rate with $H=g$, $Y=K_t s_{\mathrm{new}}$ and $s=s_{\mathrm{old}}$. <https://doi.org/10.1098/rspb.2018.2613>
