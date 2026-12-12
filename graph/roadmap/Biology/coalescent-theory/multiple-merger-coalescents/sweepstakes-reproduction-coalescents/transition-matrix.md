# The transition matrix of the Poisson–Dirichlet(α, 0)-coalescent

**The transition matrix of the Poisson–Dirichlet(α, 0)-coalescent** (Schweinsberg 2003,
Theorem 4(d) and Eqs. (73) and (78); Eldon 2026, Definition 2.6 and Eq. (12)) on the partitions
of a sample of `n` genes. From a partition `π` with `b = #π.parts` blocks to a coarsening `π'`,
whose blocks `B` each merge the `k_B = mergedCount π B` blocks of `π` they contain, the
probability is Pitman's PD(α, 0) partition probability

`α ^ (#π'.parts - 1) (#π'.parts - 1)! / (b - 1)! · ∏_{B ∈ π'} (k_B - 1 - α)_{k_B - 1}`,

with `(y)_m = y (y - 1) ⋯ (y - m + 1)` the falling factorial (`descPochhammer`). For a collision
merging `r` groups of `k_1, …, k_r ≥ 2` blocks and leaving `s` blocks untouched, `r + s` is
`#π'.parts` and the untouched blocks have factor `1`, so this is Eldon's
`p_{b; k_1, …, k_r; s} = α ^ (r + s - 1) (r + s - 1)! / (b - 1)! · ∏_i (k_i - 1 - α)_{k_i - 1}`;
at `π' = π` it is `α ^ (b - 1)`, the probability that nothing merges (`transitionMatrix_self`).
The entry is `0` when `π'` does not coarsen `π`. For `0 < α < 1` the entries are nonnegative
(`transitionMatrix_nonneg`), and each row sums to `1` by the normalisation of Pitman's partition
probability function (Pitman 1995, Proposition 9) over the coarsenings of `π`, which correspond
to the partitions of its `b` blocks. The formula is evaluated for every real `α` (with
`0 - 1 = 0` in `ℕ` for the empty sample); it is the PD(α, 0)-coalescent for `0 < α < 1`.
