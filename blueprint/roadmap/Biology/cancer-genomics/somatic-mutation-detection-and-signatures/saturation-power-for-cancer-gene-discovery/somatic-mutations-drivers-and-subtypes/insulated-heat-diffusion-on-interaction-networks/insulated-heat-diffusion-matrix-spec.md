# Insulated heat diffusion matrix: Neumann series, column sums, random walk with restart, detailed balance and equilibrium

**Insulated heat diffusion matrix: Neumann series, column sums, random walk with restart,
detailed balance and equilibrium.** Let `G` be a finite simple graph with no isolated vertices
(`0 < deg v` for every `v`), let `W i j = 1 / deg j` for adjacent `i` and `j` and `W i j = 0`
otherwise, let `0 < β ≤ 1`, and let `F = β (I - (1 - β) W)⁻¹`. Then:

1. `I - (1 - β) W` is invertible and `F = β ∑_{t ≥ 0} (1 - β) ^ t W ^ t`, a convergent series.
2. `F` is entrywise nonnegative and each column of `F` sums to `1`.
3. `F i j` is the probability that a random walk started at `j`, which at each step stops with
   probability `β` and otherwise moves to a uniformly chosen neighbour, stops at `i` (random walk
   with restart). On the states `V ⊕ V`, a walking copy `inl v` and a stopped copy `inr v` of each
   vertex, the matrix `K = fromBlocks ((1 - β) W) 0 (β I) 1` is column-stochastic, `K x y` being
   the probability of a step from `y` to `x`: from `inl v` to `inr v` with probability `β`, to
   `inl u` with probability `(1 - β) / deg v` for each neighbour `u` of `v`, and from `inr v` to
   itself with probability `1`. The probability `(K ^ t) (inr i) (inl j)` that the chain started
   at `inl j` has stopped at `i` within `t` steps tends to `F i j` as `t → ∞`.
4. `F i j deg j = F j i deg i` for all `i` and `j`; in particular `F` is in general not
   symmetric: `F i j = F j i` exactly when `F i j = 0` or `deg i = deg j`.
5. `F i j` is the heat on `i` at equilibrium when a unit heat source is placed on `j`: for every
   `j`, the column `(F i j)ᵢ` is the unique vector `x` with `x = β e_j + (1 - β) W x`, in which
   each vertex `k` passes the fraction `1 - β` of its heat `x k` to its neighbours in equal shares.

(Leiserson et al., *Nature Genetics* 47(2) (2015), Online Methods, "HotNet2", paragraph
"Heat Diffusion".)
