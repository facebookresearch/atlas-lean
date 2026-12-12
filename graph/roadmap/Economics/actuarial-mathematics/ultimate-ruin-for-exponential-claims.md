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
- [Optional stopping for martingales at two bounded stopping times](../../Probability/martingales/optional-stopping-theorem/expected-stopped-value-eq.md): with $\tau$ the first strictly negative claim epoch (or $\infty$), stop at $\tau\wedge n$ and split the expectation into the ruined and surviving terms.
- [Memoryless property characterizes the exponential law](../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/memoryless-property-characterizes-the-exponential-law.md): at step $k$, condition on the completed steps and the next gap, on survival to that step. The pre-claim reserve $U_{S_{k-1}}+cT_{k-1}$ is nonnegative. The independent claim $X_k$, conditional on exceeding that reserve, has an exponential excess of rate $\beta$.
- [Moment generating function of the exponential distribution](../../Probability/random-walks/gumbel-limit-of-the-maximal-segment-score/mgf-id-exp-measure.md): the conditional expectation of the exponential of $R$ times that excess is $\beta/(\beta-R)$. Summing over the possible first crossings $k\le n$ gives the ruined term below.
- [Mean of the exponential law](../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-id-exp-measure.md), [second moment of the exponential law](../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-sq-exp-measure.md), and [the strong law for variables with bounded second moments](../../Probability/laws-of-large-numbers/strong-law-of-large-numbers/ae-tendsto-sum-div-sub-sum-integral-div.md): the net gains per claim are independent and identically distributed with finite second moment and positive mean $c/\lambda-1/\beta$, so the claim-epoch reserve tends to infinity almost surely.
- [Dominated convergence along a countably generated filter](../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the surviving term is bounded by one and tends to zero.
- [Continuity from below for increasing families of sets](../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/tendsto-measure-i-union-at-top.md): $\{\tau\le n\}$ increases to $\{\tau<\infty\}$, so the ruined term tends to $\frac{\beta}{\beta-R}\Pr(\tau<\infty)$.

At a finite claim horizon $n$, the split is

$$e^{-Ru}=\mathbb E[M_{\tau\wedge n}]=\mathbb E[M_\tau\mathbf 1_{\{\tau\le n\}}]+\mathbb E[M_n\mathbf 1_{\{\tau>n\}}]=\frac{\beta}{\beta-R}\Pr(\tau\le n)+\mathbb E[M_n\mathbf 1_{\{\tau>n\}}].$$

The first expectation is interpreted as zero off $\{\tau\le n\}$, so no value of $M_\infty$ is needed. Passing to the limit gives the stated coefficient, since $(\beta-R)/\beta=\lambda/(\beta c)$.

## Sources

- R. Kaas, M. Goovaerts, J. Dhaene and M. Denuit, *Modern Actuarial Risk Theory*, Springer; [author recap of Chapters 1–6](https://www1feb-uva.nl/ke/act/people/kaas/Recap123456.pdf), “For exponential($\beta$) claims”, with $q=1/(1+\theta)$ and $1+\theta=c\beta/\lambda$.
