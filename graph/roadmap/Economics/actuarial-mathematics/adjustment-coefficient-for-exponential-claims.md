# Adjustment coefficient for exponential claims

In the [classical risk process](classical-risk-process-from-claim-epochs.md), suppose the claims are exponential of rate $\beta>0$ and the positive premium rate satisfies $c>\lambda/\beta$. The positive adjustment coefficient is

$$R=\beta-\frac{\lambda}{c}\in(0,\beta).$$

It is the unique $R>0$ with finite $M_X(R)=\mathbb E[e^{RX_1}]$ satisfying $\lambda(M_X(R)-1)=cR$.

## Depends on

- [Classical risk process from claim epochs](classical-risk-process-from-claim-epochs.md): exponential claim sizes in the classical model.
- [The adjustment gap](the-adjustment-coefficient/adjustment-gap.md): the root equation.

## Proof depends on

- [Moment generating function of the exponential distribution](../../Probability/random-walks/gumbel-limit-of-the-maximal-segment-score/mgf-id-exp-measure.md): $M_X(s)=\beta/(\beta-s)$ for $s<\beta$; the defining integral diverges at $s\ge\beta$ by inspection of the density.

## Sources

- R. Kaas, M. Goovaerts, J. Dhaene and M. Denuit, *Modern Actuarial Risk Theory*, Springer; [author recap of Chapters 1–6](https://www1feb-uva.nl/ke/act/people/kaas/Recap123456.pdf), “For exponential($\beta$) claims”, with loading $1+\theta=c\beta/\lambda$.
