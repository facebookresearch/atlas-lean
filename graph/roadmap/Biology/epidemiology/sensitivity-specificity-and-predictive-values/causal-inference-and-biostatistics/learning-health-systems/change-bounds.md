# Sharp endpoint bounds for a change between incomplete binary cohorts

A change in recorded proportions does not fix the change in all-episode risks. The extremes come from making opposite assignments to missing outcomes in the two periods.

**Theorem.** In each of two disjoint finite cohorts $t=0,1$, fix eligible, recorded and event counts $(N_t,r_t,e_t)$ with $0\le e_t\le r_t\le N_t$ and $N_t>0$. Known statuses are correct. Every assignment of a binary outcome to each unresolved episode is allowed, with no restrictions coupling the assignments across cohorts. Set $m_t=N_t-r_t$, $L_t=e_t/N_t$ and $U_t=(e_t+m_t)/N_t$. The minimum and maximum of the all-episode risk change (period 1 minus period 0) are $L_1-U_0$ and $U_1-L_0$.

## Proof idea

For every integer $k_t$ between zero and $m_t$ inclusive, assign events to exactly $k_t$ unresolved episodes and negatives to the rest. The complete risk is $(e_t+k_t)/N_t$; conversely every completion has this form. Subtraction is increasing in the later count and decreasing in the earlier one. Pair $k_1=0$ with $k_0=m_0$ for the minimum, then pair $k_1=m_1$ with $k_0=0$ for the maximum. This proves sharpness, not just containment. The endpoints enclose a **finite set**, not necessarily every real between them.

## Exercise: can both worst cases occur together?

For $(100,80,8)$ followed by $(100,50,3)$, marking all 20 missing before as events and all 50 missing after as negatives gives $3/100-28/100=-1/4$. Reversing these assignments gives $53/100-8/100=9/20$. Neither completion changes any recorded count.

Remove the no-coupling hypothesis: suppose the two reports actually repeat the *same* single episode with the *same* unresolved outcome. Both marginal ranges have endpoints 0 and 1, but the difference must be zero. Pairing opposite endpoints would give contradictory labels to one episode.

## Depends on

- [Eligible, recorded and event counts](cohort-counts.md)

## Proof depends on

- [Eligible, recorded and event counts](cohort-counts.md)

## Sources

- Horowitz and Manski, [*Nonparametric Analysis of Randomized Experiments With Missing Covariate and Outcome Data*](https://doi.org/10.1080/01621459.2000.10473902); [open version, §2.1, Theorem 1 and Corollary 1.1, pp. 4–5](https://eml.berkeley.edu/symposia/nsf99/papers/horowitz.pdf). The corollary crosses opposite bounds when the two marginals are unrestricted jointly. The counting proof above is the finite binary counterpart, not an application of random assignment to calendar periods.
- For the corresponding population-law result with bounded real outcomes, see [worst-case bounds for a mean with missing outcomes](../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/worst-case-bounds-for-a-mean-with-missing-outcomes.md). Its real-valued constant-fill construction is not a construction of fractional binary events in a fixed cohort.
