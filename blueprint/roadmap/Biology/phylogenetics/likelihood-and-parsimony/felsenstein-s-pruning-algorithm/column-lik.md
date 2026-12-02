# The likelihood of an alignment column

**The likelihood of an alignment column** `P(c | T, Q)`: for the states `c l ∈ S` at the
leaves `l` of the tree `T` with branch lengths, Felsenstein's site likelihood
(`FelsensteinPruning.likelihood`) of the indicator leaf data `Pi.single (c l) 1` on the pruning
tree `T.toTree Q` of the continuous-time Markov model with rate matrix `Q`, with root
distribution `π`. It is `PhyloCSF.siteLik (T.toTree Q) π c`.
For a rate matrix `Q`, nonnegative branch lengths and a probability vector `π`, it is the
probability that every leaf `l` is in state `c l`.
