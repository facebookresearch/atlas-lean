# Laplace Sparse

Dwork–Roth's pure-budget Sparse law for sensitivity-one queries requires `ε > 0` for every
cutoff `c`. At `c = 0` it returns the empty transcript. At `c > 0` the per-phase budget is `ε/c`:
the centered real Laplace scales are `2/(ε/c)` for the threshold and `4/(ε/c)` for each query.
The horizon `n` bounds the observation even if the analyst never stops and fewer than `c` hits
occur. The observation can end earlier at query exhaustion or the `c`-th hit. This is not an
integer noise law or a claim of privacy, accuracy or almost-sure termination.
