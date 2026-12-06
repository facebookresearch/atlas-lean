# Gambler-to-prophet ratios under different arrival models

For each model, take the
infimum over finite independent nonnegative reward instances with strictly positive, finite
expected maximum, of the supremum of expected stopping reward divided by expected maximum.
The joint law is known before choosing a rule. Coordinate variables are Borel measurable;
`Integrable maximumReward` expresses finiteness of the expectation. The size is `n + 1`,
excluding empty families. Stopping times allow irrevocable acceptance of at most one item,
with zero reward on no acceptance. Integrability of the stopping reward is stated explicitly.

Adversarial order is fixed and known; relabeling items makes it the identity order without
changing the infimum over instances. The i.i.d. model restricts to identical coordinate laws.
Random order (prophet secretary) averages uniformly over all permutations, with only arrived
identities and values revealed. In order selection, the supremum also chooses a permutation
before any reward is observed. Rules may depend on the instance's known law.

`IsNonadaptive` fixes item-indexed thresholds before observations. `IsAdaptive` lets the
arriving item's threshold depend on the set of previously arrived items. `IsTimeIndexed`
fixes thresholds by arrival position, irrespective of item identity. All accept the first
value meeting its threshold, including ties. These classify threshold rules; the ratio's
supremum ranges over all admissible stopping rules.

## Sources

- J. Correa, P. Foncea, R. Hoeksma, T. Oosterwijk and T. Vredeveld, *Posted Price Mechanisms and Optimal Threshold Strategies for Random Arrivals*, Mathematics of Operations Research 46(4) (2021), Sections 1.2, 3 and 4; H. Esfandiari, M. Hajiaghayi, V. Liaghat and M. Monemizadeh, *Prophet Secretary*, SIAM Journal on Discrete Mathematics 31(3) (2017); B. Peng and Z. G. Tang, *Order Selection Prophet Inequality: From Threshold Optimization to Arrival Time Design*, FOCS (2022), arXiv:2204.01425.
