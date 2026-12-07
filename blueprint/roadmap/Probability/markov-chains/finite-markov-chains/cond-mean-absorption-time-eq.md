# Mean conditional absorption time as a ratio of solutions

Let `P` be a stochastic matrix
on `{0, …, M}` and `k ≠ k'` two absorbing states with `P^t(i, k) + P^t(i, k') → 1` for every
state `i`, let `π` be a function with `P^t(i, k) → π i` for every state `i`, and let `θ` vanish at
`k` and `k'` and solve `θ j = π j + ∑_l P(j, l) θ l` at every other state `j`. Then for every
state `i` with `π i ≠ 0`, `condMeanAbsorptionTime P i k = θ i / π i`.
