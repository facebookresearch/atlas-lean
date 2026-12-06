# Replicator Fitness

Excess-payoff fitness of the polymatrix game: `f(x)_{i,a} = u_{i,a}(x) - u_i(x)`.
On the product simplex (each player's frequencies summing to one) its mean fitness vanishes
(`meanFitness_replicatorFitness_eq_zero`), so `IsSolution` for this fitness is exactly the
polymatrix replicator equation `ẋ_{i,a} = x_{i,a} (u_{i,a}(x) - u_i(x))` of the source.
