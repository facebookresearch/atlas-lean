# One breakdown or five? A policyholder's choice

A food distributor can pay ordinary spoilage bills but wants to know how often it will have to borrow. Two annual quotes cover the same equipment and the same losses. What changes if five separate breakdowns cause the same total damage as one?

## Build the loss accounts

All amounts below are **thousands of dollars**. The two possible years are one eligible breakdown causing 10 of damage (probability $3/4$), or five separate eligible breakdowns causing 2 each (probability $1/4$). Each breakdown is one occurrence. There are no other losses. The probabilities and quotes are illustrative inputs, not estimates or calculated premiums.

Both quotes have deductible 2 and maximum insurer **payment** 6, with no coinsurance. Quote O applies those terms per occurrence, with no annual cap, for an annual premium of 5. Quote A applies them once to the year's aggregate, with no occurrence-level terms, for an annual premium of 7. Before reading the table, apply the [payment rule](annual-loss-allocation.md) to the right unit for each quote.

| Year | Quote | Retained | Insurer pays | Reconciled gross | Premium + retained |
| --- | --- | ---: | ---: | ---: | ---: |
| One loss of 10 | O | 4 | 6 | 4 + 6 = 10 | 9 |
| Five losses of 2 | O | 10 | 0 | 10 + 0 = 10 | 15 |
| One loss of 10 | A | 4 | 6 | 4 + 6 = 10 | 11 |
| Five losses of 2 | A | 4 | 6 | 4 + 6 = 10 | 11 |

In the one-breakdown year the insurer pays the six-unit layer between 2 and 8. The policyholder bears the deductible of 2 **and** the last 2 above that layer. In the five-breakdown year no individual loss exceeds 2. The per-occurrence payment is therefore zero, but the annual aggregate is still 10. The premium never enters the gross-loss reconciliation.

To isolate the deductible from the limit, remove both payment caps but keep the deductible at 2. Quote O then retains 2 and pays 8 in the one-breakdown year, but retains 10 and pays 0 in the five-breakdown year. Quote A retains 2 and pays 8 in either year. Each pair still sums to 10. Put the six-unit payment limits back before comparing the actual quotes.

## Choose under two objectives

Use the [quoted cost and budget criteria](quoted-cost-and-budget.md). Quote O's expected total cost is $(3/4)9+(1/4)15=10.5$; quote A's is 11. The cost-only choice is **O**, a saving of 500 dollars per year on average. This is not a claim that O is cheaper in every year.

The distributor has 4,000 dollars set aside for **retained loss**, with premiums separately funded. Under O, the retention strictly exceeds 4 only in the five-breakdown year: probability $1/4$. Under A it equals 4 in both years: breach probability zero. If the distributor requires a breach probability no greater than 10%, only **A** qualifies. It costs 500 dollars more on average to avoid a 6,000-dollar cash shortfall in one year out of four in this model. [Financing that shortfall](financing-retained-loss.md) would change cash flows, not the gross loss or the insurer's payment.

**Check the turning point.** If the probability of five breakdowns is instead $p\in[0,1]$, quote O costs $9+6p$ in expectation while A still costs 11. They tie at $p=1/3$. The budget cutoff is different: O breaches with probability $p$, so O also meets the 10% constraint exactly when $p\leq 1/10$. Under the original probabilities, neither quote is best on both criteria: O minimizes mean cost, while A protects the retained-loss budget. With different terms, budgets, or loss patterns, the ranking must be calculated again.

## Sources for the calculation

The numbers are constructed for this exercise. The contract conventions come from *Loss Data Analytics*, [§3.4, “Coverage Modifications”](https://openacttexts.github.io/Loss-Data-Analytics/ChapSeverity.html#S:CoverageModifications) and [§5.3.2, “Stop-loss Insurance”](https://openacttexts.github.io/Loss-Data-Analytics/ChapAggLossModels.html#stop-loss-insurance); the finite expectation is from OpenStax, [*Introductory Statistics 2e*, §4.2](https://openstax.org/books/introductory-statistics-2e/pages/4-2-mean-or-expected-value-and-standard-deviation).
