# Minimum completion time for metric freeze-tag

**Question as posed (TOPP 35).** In a metric space, one point is active and all other sites initially have an inactive agent. Each active agent moves at unit speed and can activate another by reaching its site. Is minimizing the last activation time NP-hard for the Euclidean or the $L_1$ plane? Can a general finite metric admit an approximation ratio asymptotically better than logarithmic in the number of sites?

## Depends on

- [Polynomial-time many-one reduction](../../../../../TheoryOfComputation/structural-complexity/cook-levin-and-np-theory/binary-encoding-of-cnf-formulas/poly-many-one-red.md)
- [The complexity class NP](../../../../../TheoryOfComputation/structural-complexity/time-and-space-classes/the-classes-p-np-and-conp/np.md)
- [Metric cost function](../../../../algorithm-design-and-optimization/approximation-algorithms/double-tree-approximation-for-metric-tsp/is-metric-cost.md)
- [Approximation algorithms and approximation ratios](../../../../algorithm-design-and-optimization/approximation-algorithms/lp-based-approximation/part-01/approximation-algorithms-and-approximation-ratios.md)

A metric supplies travel times, and an activation schedule records the first visit to each site.

## Proof depends on

The question does not assume an answer.

## Expansion

Start with a single active point. Distinguish the exact optimum in a fixed planar metric from approximation of the latest activation time in an arbitrary finite metric.

## Sources

- [The Open Problems Project, problem 35](https://topp.openproblem.net/p35).
