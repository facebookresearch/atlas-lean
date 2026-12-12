# Transition Matrix

The one-generation transition matrix of the number of beneficial individuals in the
Dirichlet-type Cannings model with population size `N` and selection coefficient `s`, on the
states `0, …, N`. Its entry `(k, j)` is
`E[C(N, j) p_k(W)^j (1 - p_k(W))^(N - j)]`, the probability that a binomial
`Bin(N, p_k(W))` count equals `j`, averaged over the paintbox `W_i = Y_i / ∑ Y_ℓ` built from
independent `Y_1, …, Y_N` with common law `μ`, and `p_k(W)` is the probability of picking a
beneficial parent (`beneficialParentProb`). The binomial and probability readings need `μ` to
be a probability law of a positive variable and `0 ≤ s ≤ 1`, the model's setting; the definition
assumes neither. A nonintegrable integrand gives the junk value `0`.
