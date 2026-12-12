# Strict ruin occurs at a claim epoch

In the [classical risk process](classical-risk-process-from-claim-epochs.md), let $u\ge 0$ and $c>0$. Almost surely, for every $n\ge 0$,

$$U_{S_n}=u+cS_n-\sum_{i=1}^{n}X_i.$$

On the same full-probability set, the event that $U_t<0$ for some $t\ge 0$ is equivalent to the event that $U_{S_n}<0$ for some $n\ge 1$. A post-claim reserve equal to zero does not satisfy this strict inequality.

## Depends on

- [Classical risk process from claim epochs](classical-risk-process-from-claim-epochs.md): reserve, claim epochs, and the strict ruin event.

## Proof depends on

- [Divergence of renewal epochs](../../Probability/point-processes/renewal-processes/ae-tendsto-arrival-time.md): the positive exponential gaps have no finite accumulation time.
- [Positive exponential interarrival times](../../Probability/point-processes/poisson-processes/ae-interarrival-pos.md) and [Strictly increasing arrival times](../../Probability/point-processes/poisson-processes/arrival-time-strict-mono.md): the intervals $[S_n,S_{n+1})$ are well defined almost surely.
- [Count between arrival times](../../Probability/point-processes/poisson-processes/count-of-gap.md): there are exactly $n$ claims on $[S_n,S_{n+1})$, where $U_t\ge U_{S_n}$ by nonnegative premium income.

## Sources

- R. Kaas, M. Goovaerts, J. Dhaene and M. Denuit, *Modern Actuarial Risk Theory*, Springer; [author recap of Chapters 1–6](https://www1feb-uva.nl/ke/act/people/kaas/Recap123456.pdf), entries “Classical ruin process” and “Ruin probability”, together with the inclusive interarrival-count identity above.
