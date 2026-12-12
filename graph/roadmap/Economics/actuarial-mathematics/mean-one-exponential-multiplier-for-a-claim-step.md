# Mean-one exponential multiplier for a claim step

In the [classical risk process](classical-risk-process-from-claim-epochs.md), let $M_X(s)=\mathbb E[e^{sX_1}]$. Suppose $R>0$ has $M_X(R)<\infty$ and satisfies the adjustment equation $\lambda(M_X(R)-1)=cR$. For each $n\ge 0$, the nonnegative multiplier $L_n=e^{R(X_{n+1}-cT_n)}$ is integrable, with

$$\mathbb E[L_n]=M_X(R)\frac{\lambda}{\lambda+cR}=1.$$

## Depends on

- [Classical risk process from claim epochs](classical-risk-process-from-claim-epochs.md): the independent claim and waiting time in each step.
- [The adjustment gap](the-adjustment-coefficient/adjustment-gap.md): the root equation.

## Proof depends on

- [Moment generating function of the exponential distribution](../../Probability/random-walks/gumbel-limit-of-the-maximal-segment-score/mgf-id-exp-measure.md): evaluate the gap transform at $-cR$, not $+cR$.
- [Expectation of a product of independent functions factors](../../Probability/laws-of-large-numbers/kolmogorov-s-three-series-theorem/three-series-theorem/integral-mul-of-indep-comp.md): factor the claim MGF and the gap transform.

## Sources

- R. Kaas, M. Goovaerts, J. Dhaene and M. Denuit, *Modern Actuarial Risk Theory*, Springer; [author recap of Chapters 1–6](https://www1feb-uva.nl/ke/act/people/kaas/Recap123456.pdf), adjustment coefficient in the ruin-theory column, with the independent-product and exponential-transform identities above.
