# Is Absorption Time Function

`t` solves the **absorption-time equations** of the Moran process (Birth-death
updating) on `D_k` with mutant fitness `r`: `t ∅ = 0` and `t univ = 0` (fixation and
extinction are absorbing, so no further steps are taken), and for every other mutant
set `S`, `t S = 1 + ∑ i, ∑ j ∈ neighbors k i, (fᵢ / ∑ f) * (1 / deg i) * t (replace S i j)`,
where `i` ranges over all vertices (the reproducer is chosen with probability
proportional to fitness) and `j` over the neighbours of `i` (the offspring is placed
on a uniformly random neighbour).
