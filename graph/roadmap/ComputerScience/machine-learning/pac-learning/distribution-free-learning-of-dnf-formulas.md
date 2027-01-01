# Distribution-free PAC learning of DNF formulas

Can arbitrary polynomial-size disjunctive-normal-form rules be PAC learned efficiently from random labeled examples under any input distribution?

## What would settle it

Construct a learner with running time and sample count polynomial in dimension, target size, inverse error, and the relevant confidence parameter, and prove its PAC guarantee for every distribution. Specify examples-only versus membership-query access and proper versus improper output.

## Depends on

- [Efficient PAC learning of representation classes](computational-complexity-of-learning/efficient-pac-learning-of-representation-classes.md): the learner with random examples, its guarantee under every input distribution, and proper and improper output.
- [Satisfaction of a DNF formula](../../../TheoryOfComputation/counting-complexity/karp-luby-algorithm-for-dnf-counting/dnf-sat.md): DNF formulas, the representations of the targets, and their truth at an input.
- [Feasible instances of MINIMUM DISJUNCTIVE NORMAL FORM](../../../TheoryOfComputation/np-completeness/satisfiability/logic-problems/minimum-disjunctive-normal-form-feasible.md): when a Boolean function has a DNF formula with at most $K$ terms, the bound on the target's size.

## Expansion

This node records a research question, not a result. The learner linked above draws random examples only. A good expansion adds a page for the other access mode, efficient PAC learning with membership queries under every input distribution; [Randomized membership-query learner as a family of decision trees](../../../TheoryOfComputation/circuit-complexity/learning-under-the-uniform-distribution/membership-query-learner.md) measures error under the uniform distribution only. The question can then be stated for one access mode and one kind of output, proper or improper, at a time. This page stays a question until a settling source resolves it.

## Status

The cited sources pose this as an open question in the versions cited; this page does not certify its present status.

Alman, Nadimpalli, Patel and Servedio describe progress on the distribution-free problem as limited and record that the fastest known algorithms take time n^{O(s)} for small s and 2^{Õ(n^{1/3})} in general; their own results use membership queries.

This page records the cited research question and asserts no theorem or present-status certification.

## Sources

- Josh Alman et al., *DNF Learning via Locally Mixing Random Walks*, arXiv:2505.18839v1 (2025), §1.1. <https://arxiv.org/abs/2505.18839v1>
