# Expected numbers of clonal and subclonal passenger mutations

**Expected numbers of clonal and subclonal passenger mutations** (Bozic, Gerold and Nowak
2016, Results, Eqs. (5)–(7); Methods, Eqs. (37)–(46)). Let the cells of a tumour grown from one
cell divide at rate `b` and die at rate `d`, with `0 ≤ d < b`, let `δ = d / b`, and let `u` be real
(for `0 ≤ u ≤ 1`, the probability that a division gives a new passenger). Write
`μ_z = fractionLaw z δ`, the law, in the large-time model, of the eventual cell fraction of a
passenger with a surviving lineage that arose beside `z ≥ 1` other cells
(`PassengerMutationFraction.eventual_passenger_fraction`), and `p = 1 / (1 + δ)`. For a set `S`
of cell fractions, `IsFirstStepSolution u δ S m` states the source's equations for the expected
number of passengers whose eventual fraction lies in `S`, conditioned on non-extinction:
`m 1 = u (1 - δ) μ_1(S) + m 2`, `m k = u (1 - δ) / (1 + δ) μ_k(S) + p m (k + 1) + (1 - p) m (k - 1)`
for `k ≥ 2`, and `m k → 0` as `k → ∞`; the source's expected number is `m 1`. For `k ≥ 2` the
equations use the probabilities `p` and `1 - p` that the process without conditioning next divides
or loses a cell. The series below run over the numbers `z = 1, 2, …` of other cells.

* For every set `S` such that `∑_{z ≥ 1} μ_z(S)` converges, the equations have a solution, and
  every solution has `m 1 = ∑_{z ≥ 1} u μ_z(S)`.
* **Subclonal passengers.** For `0 < α < 1` and `q = 1 - α (1 - δ)`: `μ_z((α, 1)) = q^z - δ^z`
  for every natural `z`, the equations for `S = (α, 1)` have a solution, and every solution has
  `m 1 = ∑_{z ≥ 1} u (q^z - δ^z) = u (1 - α) / ((1 - δ) α)`.
* **Clonal passengers.** `μ_z({1}) = δ^z` for every natural `z`, the equations for `S = {1}` have
  a solution, and every solution has `m 1 = ∑_{z ≥ 1} u δ^z = δ u / (1 - δ)`.
* **Allele-frequency form.** For `0 < f < 1/4`, taking the allele frequency of a mutation to be
  half its cell fraction, the equations for the cell fractions `x` with `x / 2 ∈ (f, 1/4)` have a
  solution, and every solution has `m 1 = u / (2 (1 - δ)) (1/f - 1/0.25)`.
* For all real `u'` and `δ'`, `u / (2 (1 - δ)) (1/f - 1/0.25) = u' / (2 (1 - δ')) (1/f - 1/0.25)`
  for every `0 < f < 1/4` if and only if `u / (1 - δ) = u' / (1 - δ')`: this `1/f` law determines
  `u / (1 - δ)`, and pairs `(u, δ)` with the same `u / (1 - δ)` give the same law.
