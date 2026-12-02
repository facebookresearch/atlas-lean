# Ons regret le

Explicit Online Newton Step regret bound: cumulative regret against any
point of the set, from the pre-tuning inequality in the proof of Lemma 4.6
and the log-determinant estimate in the proof of Theorem 4.5 of E. Hazan,
*Introduction to Online Convex Optimization*, second edition.

In the finite-dimensional real space of the given dimension, the decision set
is bounded and convex of diameter at most the stated bound, the
exp-concavity parameter is positive with exp-concave losses on the set, the
supplied directions satisfy the supporting inequality at each play with the
stated norm bound, and the plays form an Online Newton Step run. The step
and the initial precision are positive and satisfy both step restrictions:
twice the step at most the exp-concavity parameter, and twice the step times
the product of the two bounds at most one.
