# Ons regret le hazan

Tuned Online Newton Step regret bound (Theorem 4.5), with the parameter
choices `γ = min (1 / (G * D)) α / 2` and `ε = 1 / (γ ^ 2 * D ^ 2)` written
out: cumulative regret against any point of the set.

In the finite-dimensional real space of the given dimension, the decision set
is bounded and convex of diameter at most the stated bound, the
exp-concavity parameter is positive with exp-concave losses on the set, the
supplied directions satisfy the supporting inequality at each play with the
stated norm bound, and the plays form an Online Newton Step run. Both bounds
are positive and the horizon is at least four.
