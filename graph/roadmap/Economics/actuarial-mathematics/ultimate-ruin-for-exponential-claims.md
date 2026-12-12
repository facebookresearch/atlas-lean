# Ultimate ruin for exponential claims

In the [classical risk process](classical-risk-process-from-claim-epochs.md), suppose the claim law is exponential of rate $\beta>0$ and the premium rate satisfies $c>\lambda/\beta$. Set $R=\beta-\lambda/c$ and $q=\lambda/(\beta c)$. For every initial reserve $u\ge 0$,

$$\psi(u)=q\,e^{-Ru}.$$

In particular $\psi(0)=q<1$ with the strict ruin convention. Because $q>0$, no faster exponent than $R$ gives an exponential bound with a fixed finite prefactor for all $u\ge 0$ in this model.

## Depends on

- [Classical risk process from claim epochs](classical-risk-process-from-claim-epochs.md): the strict ultimate ruin probability, including $u=0$.
- [Adjustment coefficient for exponential claims](adjustment-coefficient-for-exponential-claims.md): the positive rate $R$.

## Proof depends on

- [Strict ruin occurs at a claim epoch](strict-ruin-occurs-at-a-claim-epoch.md): use the first strictly negative claim-epoch reserve as the stopping index.
- [Exponential martingale at claim epochs](exponential-martingale-at-claim-epochs.md): the stopped exponential starts at $e^{-Ru}$.
- [Optional stopping for martingales at two bounded stopping times](../../Probability/martingales/optional-stopping-theorem/expected-stopped-value-eq.md): first stop at ruin or at a deterministic claim number, whichever occurs first.
- [Memoryless property characterizes the exponential law](../../Probability/distributions/continuous/exponential-distribution/memoryless-property-characterizes-the-exponential-law.md): condition on the pre-claim reserve to identify the positive overshoot at ruin.
- [Moment generating function of the exponential distribution](../../Probability/random-walks/gumbel-limit-of-the-maximal-segment-score/mgf-id-exp-measure.md): the conditional overshoot contributes the factor $\beta/(\beta-R)$ to the stopped exponential.
- [Mean of the exponential law](../../Probability/distributions/continuous/exponential-distribution/integral-id-exp-measure.md), [second moment of the exponential law](../../Probability/distributions/continuous/exponential-distribution/integral-sq-exp-measure.md), and [the strong law for variables with bounded second moments](../../Probability/laws-of-large-numbers/strong-law-of-large-numbers/ae-tendsto-sum-div-sub-sum-integral-div.md): the net gains per claim are independent and identically distributed with finite second moment and positive mean $c/\lambda-1/\beta$, so the claim-epoch reserve tends to infinity almost surely.
- [Dominated convergence along a countably generated filter](../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): before ruin the exponential is at most one, and its contribution on surviving paths tends to zero as the claim horizon grows.

## Sources

- R. Kaas, M. Goovaerts, J. Dhaene and M. Denuit, *Modern Actuarial Risk Theory*, Springer; [author recap of Chapters 1–6](https://www1feb-uva.nl/ke/act/people/kaas/Recap123456.pdf), “For exponential($\beta$) claims”, with $q=1/(1+\theta)$ and $1+\theta=c\beta/\lambda$.
