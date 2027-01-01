# Multi resource fair allocation

- [Task demands of the Leontief multi-resource allocation model](leontief-multi-resource-allocation-model.md)
- [Dominant resource fairness mechanism](dominant-resource-fairness-allocation-rule.md)
- [Round properties of dominant resource fairness](dominant-resource-fairness-round-properties.md)
- [Dominant resource fairness with positive demands](dominant-resource-fairness-with-positive-demands.md)
- [Each user needs a resource saturated by DRF](drf-saturated-resource.md)
- [Pareto optimality of DRF](drf-pareto-optimality.md)
- [Sharing incentive and bottleneck fairness of DRF](drf-sharing-incentive.md)
- [Envy-freeness of DRF](drf-envy-freeness.md)
- [Group strategyproofness of DRF](drf-group-strategyproofness.md)
- [Population monotonicity of DRF for positive demands](drf-population-monotonicity.md)
- [A strict gain over the equal split at equal capacities](strict-gain-at-equal-capacities.md)
- [The sharing incentive forces an equal split of the unchanged resource](equal-split-of-the-unchanged-resource.md)
- [Impossibility of resource monotonicity under the sharing incentive and Pareto efficiency](resource-monotonicity-impossibility.md)

## Scope of the guarantees

For divisible tasks and resources, unweighted dominant resource fairness (DRF) combines Pareto optimality, the sharing incentive, envy-freeness and group strategyproofness even when some demands vanish. Pareto optimality concerns the users' Leontief utilities, not the total amount allocated. The [common dominant share](dominant-resource-fairness-with-positive-demands.md) and the population monotonicity guarantee assume strictly positive demands. Increasing the supply of a resource, unlike removing a user under that assumption, can lower an existing user's allocation: see [Impossibility of resource monotonicity under the sharing incentive and Pareto efficiency](resource-monotonicity-impossibility.md).

If only whole tasks count, even with divisible resources, no allocation rule can guarantee Pareto optimality, the sharing incentive and individual strategyproofness together.

## Sources

- D. C. Parkes, A. D. Procaccia and N. Shah, "Beyond dominant resource fairness: extensions, limitations, and indivisibilities", *ACM Transactions on Economics and Computation* 3(1), Article 3 (March 2015), doi:[10.1145/2739040](https://doi.org/10.1145/2739040), [journal version](https://www.cs.toronto.edu/~nisarg/papers/beyondDRF.teac.pdf), Sections 2.2 and 2.3 (pp. 3:5 to 3:6), Section 3, Theorem 3.1 and Lemma 3.2 (pp. 3:7 to 3:11), and Section 5.1, Theorem 5.1 (p. 3:16).
- A. Ghodsi, M. Zaharia, B. Hindman, A. Konwinski, S. Shenker and I. Stoica, "Dominant resource fairness: fair allocation of multiple resource types", *8th USENIX Symposium on Networked Systems Design and Implementation (NSDI 11)*, Boston, MA, 2011, <https://www.usenix.org/legacy/event/nsdi11/tech/full_papers/Ghodsi.pdf>, Section 6.1.3, Theorem 6 (p. 8) and Appendix A.2, Theorems 9 to 14 (pp. 13 to 14).
