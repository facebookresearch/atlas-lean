# Activation Probability

Probability that at least `k` vertices of the closed neighbourhood are active when the four
lattice neighbours are independently active with probability `x`, each long-edge neighbour at
displacement `v` is independently present and active with probability `p_v x`, and the center is
active (`f⁺`, equation (5.2) of Janson et al.) or inactive (`f⁻`, equation (5.3)). This is the
mass of `activeNeighbourLaw` on `[k − 1, ∞)` or `[k, ∞)`, with natural subtraction, so threshold
zero gives probability one in both cases.
