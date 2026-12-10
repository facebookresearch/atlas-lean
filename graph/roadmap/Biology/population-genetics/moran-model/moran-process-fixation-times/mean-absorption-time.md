# Mean absorption time of the Moran process

For `N` individuals, relative fitness `r > 0`
of type A and `0 ≤ i ≤ N` individuals of type A, the mean number of steps `t_i` until one type is
fixed, defined as the mean absorption time `StochasticMatrix.meanAbsorptionTime` of the Moran
chain `moranMatrix N hr` from `i`, the tail sum `∑_{t ≥ 0} (1 - P^t(i, 0) - P^t(i, N))` of its
`t`-step transition probabilities; an index `i > N` is read as `N`.
