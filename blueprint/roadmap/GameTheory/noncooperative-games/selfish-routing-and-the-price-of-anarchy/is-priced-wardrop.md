# Priced Wardrop equilibrium with reservation utility

On a finite set of parallel links,
require real-valued latencies `ℓ i` continuous and nondecreasing on `[0, ∞)` and prices `p i ≥ 0`.
Each real link `i` is a one-edge path with cost `ℓ i (x i) + p i` at flow `x i`. An extra
one-edge path of constant cost `R` carries the unused demand `d - ∑ i, x i`. The augmented flow
must be feasible for demand `d` and Wardrop on these paths of one commodity. Thus ties with `R`
permit unused demand, and if there are no real links the only condition is `0 ≤ d`.
See Acemoglu and Ozdaglar (2007), Definition 2.1 and Lemma 2.1, for the real-valued case.
