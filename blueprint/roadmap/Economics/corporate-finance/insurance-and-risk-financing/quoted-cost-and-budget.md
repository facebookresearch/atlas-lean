# Expected cost and retained-loss budgets for quoted policies

A price tag and a cash buffer answer different questions. Count the premium when comparing the policyholder's cost. When the question is whether retained claims exhaust a loss budget, count the claims, not the premium.

**Definition.** At a fixed loss budget, the comparison assigns each quoted policy a pair: its mean annual cost and the probability that its retained loss breaches the specified budget. Let a finite list of mutually exclusive annual scenarios cover all possibilities in the model, with given probabilities $p_s\geq0$ summing to one. For quote $j$, let $R_j(s)\geq0$ be its retained loss in scenario $s$ and $q_j\geq0$ its fixed annual premium. Use the same currency, date convention and scenarios for both quotes. Ignore fees, financing costs and discounting in this comparison. The policyholder's annual total cost is $q_j+R_j(s)$, with mean

$$
M_j=q_j+\sum_s p_sR_j(s).
$$

For a separately stated retained-loss budget $b\geq0$, the breach probability is

$$
T_j(b)=\sum_{s:R_j(s)>b}p_s=1-F_j(b),
$$

where $F_j(b)=\Pr(R_j\leq b)$. Equality is within budget. A budget for *total spending* would test $q_j+R_j(s)>b$ instead. A budget for retentions corresponds to a borrowing trigger under the [cash-first funding rule](financing-retained-loss.md).

A cost-only buyer minimizes $M_j$. A buyer who tolerates a breach in at most a fraction $\varepsilon$ of years first keeps only quotes with $T_j(b)\leq\varepsilon$, then can choose the lowest mean among those. If no quote meets the bound, no quote is feasible. This tail probability uses a specified budget; [value at risk](../../asset-pricing-and-financial-risk/part-02/value-at-risk/value-at-risk.md) fixes a probability level instead and finds a loss threshold. [Expected shortfall](../../asset-pricing-and-financial-risk/part-01/expected-shortfall/expected-shortfall.md) measures tail loss severity, not the frequency counted here.

## Depends on

- [Annual loss allocation](annual-loss-allocation.md): determine each scenario's retention.
- [Distribution function of a finitely supported loss](../../asset-pricing-and-financial-risk/part-01/expected-shortfall/cdf-loss-law-eq.md): the mass at or below the budget is $F_j(b)$.
- [Measure of a set under a finite probability mass function](../../../Probability/distributions/discrete/finite-distributions-as-probability-measures/to-measure-apply-fintype.md): sum the weights of the breach event.

## Proof depends on

This defines the ordered pair $(M_j,T_j(b))$. For the event sum, use the [finite event probability formula](../../../Probability/distributions/discrete/finite-distributions-as-probability-measures/to-measure-apply-fintype.md); the [finite-loss CDF](../../asset-pricing-and-financial-risk/part-01/expected-shortfall/cdf-loss-law-eq.md) includes all scenarios exactly at the threshold.

## Sources

- OpenStax, *Introductory Statistics 2e*, [§4.2, “Mean or Expected Value and Standard Deviation”](https://openstax.org/books/introductory-statistics-2e/pages/4-2-mean-or-expected-value-and-standard-deviation): probability-weighted finite mean. Apply it to a fixed premium plus retained losses.
- OpenStax, *Introductory Statistics 2e*, [§3.3, “The Addition Rule”](https://openstax.org/books/introductory-statistics-2e/pages/3-3-two-basic-rules-of-probability): add the probabilities of mutually exclusive scenarios. Independence across scenarios is neither needed nor assumed.
