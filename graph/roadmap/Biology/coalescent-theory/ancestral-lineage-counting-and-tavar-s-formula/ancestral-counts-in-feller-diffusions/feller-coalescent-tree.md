# Feller diffusion coalescent tree

For drift `α ∈ ℝ`, finite initial mass
`x₀ > 0`, and observation time `t > 0`, a Feller branching genealogy exists, and
every such genealogy is a time-inhomogeneous pure-birth tree. Its per-lineage rate
at `0 ≤ u < t` is `α / (1 - exp (-α * (t - u)))` when `α ≠ 0`, and `1 / (t - u)`
when `α = 0`. Offspring of all current lineages have the independent shifted-geometric
transition law conditional on the entire unmarked tree history.

The rate diverges at `t`, and the lineage count tends almost surely to infinity
conditional on positive terminal mass. This conditioning has positive probability;
extinct trees are empty. For `0 < s < t`, the restriction to `[0,t-s]` is the
reconstructed linear birth–death tree with the same founders, effective rates
`birthRate α s` and `deathRate α s`, and per-lineage rate
`b * (1 - extinctionProb b d (t - s - u))`. Both rates are positive, their difference
is `α`, and their ratio is `exp (-α*s)`. These relations determine the rates uniquely
for `α ≠ 0`; the critical rates are `1/s`, the limits as `α → 0`.

`IsFellerGenealogy` uses the spatial branching construction and the càdlàg version
of the unmarked tree, with generator `x f''/2 + α x f'`. Terminal family masses
are decorations and are not included in the pure-birth conditioning history.
Existence is separate from the universal law assertion.

## Sources

- Conrad J. Burden and Robert C. Griffiths, "Coalescence and sampling distributions for Feller diffusions", Theoretical Population Biology 155 (2024), 67–76, https://doi.org/10.1016/j.tpb.2023.12.001; arXiv:2210.12894v2, https://arxiv.org/abs/2210.12894v2, Section 5, Lemma 2 and Theorem 3.
