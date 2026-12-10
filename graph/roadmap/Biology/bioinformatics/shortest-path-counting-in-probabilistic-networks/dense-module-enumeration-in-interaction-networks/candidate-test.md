# Candidate test of the reverse search for dense modules, with its operation count

For
weights `W : V → V → ℝ` on the linearly ordered nodes `V`, a threshold `θ`, a module `U` and a
node `v`, `candidateTest W θ U v` is the following computation in Cslib's cost monad `TimeM`, with
`S = insert v U`. It computes the weighted degree `d x = ∑_{y ∈ S \ {x}} W x y` in `S` of `v`, and
then of each `u ∈ U` in increasing order, and whether every `u ∈ U` has `d v < d u`, or `d v = d u`
and `v < u`. It computes the pair sum `P = ∑_{i, j ∈ S, i < j} W i j`, and `ρ = 1` if `S` has one
node and `ρ = P / C(|S|, 2)` otherwise. It returns `true` iff every `u ∈ U` passes and `θ ≤ ρ`.
Cost model: one operation for each weight `W x y` read; `2` for each `u ∈ U`, comparing `d v` with
`d u` and `v` with `u`; `|S|` for each `i ∈ S`, comparing `i` with the nodes of `S` to select the
`j > i`; and `1` for comparing `θ` with `ρ`. Additions, the division, set operations on modules,
the iteration over nodes and the control flow are free.

## Sources

- E. Georgii, S. Dietmann, T. Uno, P. Pagel and K. Tsuda, Bioinformatics 25 (2009), 933–940, Section 2.1: the weighted degree of Definition 2, the child condition of Definition 3, the density of Eq. (1) and the density test of Algorithm 1; the cost model is not the source's.
