# Earned exposure and observed claim ratios

Earned exposure measures the amount of coverage actually provided during the observation period. For example, with car-years as the unit, one car covered throughout a year contributes one car-year and a car covered only for half that year contributes half a car-year. A count of policies in force at year-end is not the time they were covered.

**Definition.** Fix a coverage, observation period, valuation date and exposure unit. The observed claim record of class $j$ consists of its earned exposure $e_j$, a positive real number, its number $n_j$ of observed claims, a nonnegative integer, and one nonnegative real loss $x_{jk}$ for each claim $k=1,\ldots,n_j$. All losses are recorded on the same basis. Write $L_j=\sum_{k=1}^{n_j}x_{jk}$ for the total recorded loss. If $n_j=0$, the list of losses is empty and $L_j=0$.

For disjoint classes, assign each covered unit of time and each claim to exactly one class. Use the same claim population in count and loss: for example, count reported claims and sum payments to date on those claims, including zero payments. A paid-to-date amount is an observation at the valuation date, not an estimate of the ultimate loss.

The ratios of this record are [claim frequency](frequency.md) $f_j$ and [loss cost](loss-cost.md) $c_j$ per unit of exposure, and [mean severity](severity.md) $s_j$ per claim when $n_j>0$. A class with no claims has no observed mean severity.

## Sources

- G. Werner and C. Modlin, [*Basic Ratemaking*, 5th ed. (2016)](https://www.casact.org/sites/default/files/old/studynotes_werner_modlin_ratemaking.pdf), ch. 1, Basic Insurance Terms (exposure) and Basic Insurance Ratios (frequency, severity, pure premium); ch. 6, Common Ratios Involving Loss Statistics (not read; unverified). The choice of paid-to-date amounts on reported claims fixes the convention for this example.
