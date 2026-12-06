# Solve VS

The bounded-depth form of solveVS. Only calls with positive fuel and at most `δ * (δ + 1)`
witnesses sample a fresh uniform permutation and compute a basis; other calls return `none`.
Nonfailure at fuel `δ + 1` uses the true dimension `δ`, correct oracles, a repetition-free
listing of the ground set and empty initial witnesses.
