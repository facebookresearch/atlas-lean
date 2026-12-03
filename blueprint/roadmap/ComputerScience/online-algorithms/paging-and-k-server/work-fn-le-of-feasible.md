# Work Fn le of feasible

On a finite point type with `k ≥ 1`, let `w` be 1-Lipschitz in the matching
distance (`w X ≤ w C + matchDist C X`). For every configuration `C` and every
feasible trace `τ` (each configuration has a server at its request), folding the
work-function steps for the requests of `τ` over `w` gives at `X` at most
`w C + traceCost C τ + matchDist (lastConfig C τ) X`: the starting value, the
cost of serving `τ` from `C`, and the final relocation to `X`.
