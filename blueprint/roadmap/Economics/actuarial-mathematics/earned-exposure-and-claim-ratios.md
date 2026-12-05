# Earned exposure and observed claim ratios

Earned exposure measures the amount of coverage actually provided during the observation period. Frequency divides a claim count by exposure; mean severity divides the corresponding loss by the count; loss cost divides that loss by exposure.

Fix a coverage, observation period, valuation date and exposure unit. For example, with car-years as the unit, one car covered throughout a year contributes one car-year and a car covered only for half that year contributes half a car-year. Use disjoint classes and assign each covered unit of time and each claim to exactly one class. A count of policies in force at year-end is not the time they were covered.

In class $j$, let $e_j>0$ be earned exposure, $n_j$ the nonnegative integer number of observed claims, and $x_{jk}\geq 0$ the recorded loss for its $k$th claim, on a common basis. Write $L_j=\sum_{k=1}^{n_j}x_{jk}$, with the empty sum equal to zero. Use the same claim population in count and loss: for example, count reported claims and sum payments to date on those claims, including zero payments. Do not divide losses on one accident-period cohort by exposure or counts from another.

**Definition.** With these observations, define the class frequency, loss cost and (for a nonempty claim population) mean severity by

$$
 f_j=\frac{n_j}{e_j},\qquad c_j=\frac{L_j}{e_j},\qquad s_j=\frac{L_j}{n_j}\quad(n_j>0).
$$

Here $f_j$ is claims per unit of exposure, $c_j$ is currency per unit of exposure and $s_j$ is currency per claim. A claim with a recorded payment of zero is an observation of zero; a class with no claims has **no observed mean severity**. These ratios summarize the record at the specified date. Calling a paid-to-date amount an ultimate loss would silently substitute an estimate for an observation.

## Depends on

None.

## Proof depends on

None; these are definitions.

## Sources

- G. Werner and C. Modlin, [*Basic Ratemaking*, 5th ed. (2016)](https://www.casact.org/sites/default/files/old/studynotes_werner_modlin_ratemaking.pdf), ch. 1, “Basic Insurance Terms” (exposure) and “Basic Insurance Ratios” (frequency, severity, pure premium); ch. 6, “Common Ratios Involving Loss Statistics.” The choice of paid-to-date amounts on reported claims fixes the convention for this example.
