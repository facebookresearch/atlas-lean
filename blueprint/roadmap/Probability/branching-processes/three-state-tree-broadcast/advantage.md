# Advantage

For `-1/2 ≤ lam ≤ 1`, the reconstruction advantage for the finite-depth three-state
tree broadcast is defined as follows. The root is uniform and the channel has stay
probability `(1 + 2 * lam) / 3` and probability `(1 - lam) / 3` of each other spin.
At each vertex the number of children follows the given
state-independent offspring law (in particular, fixed or Poisson), and conditional on the
parent and count their spins are drawn independently. The depth-zero observation is the
spin; at successor depth it is the multiset of child observations. The advantage averages
the half-L1 distance between the Bayes posterior and the uniform prior, weighting each
observation by its marginal mass. Observations of zero mass contribute zero.
