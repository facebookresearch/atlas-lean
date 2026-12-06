# Full-support probability distribution on faces with `k` vertices

A function
`prob : Finset ℕ → ℝ` is a weighting of the faces of `K` with `k` vertices when `prob σ = 0` for
`σ ∉ facesOfCard K k`, `prob σ > 0` for `σ ∈ facesOfCard K k`, and
`∑ σ ∈ facesOfCard K k, prob σ = 1`.

If `K` is pure of dimension `d`, a weighting at `k = d + 1` is a top weighting. At lower ranks
the predicate describes any full-support law on that rank, not necessarily the one induced from a
given top law.

## Remarks

Dinur and Kaufman (FOCS 2017, Section 3.1) start from a pure complex with an arbitrary probability
distribution on its top faces; they do not define a weighting as an arbitrary real function at one
rank, as this predicate does.

A consequence, not part of the definition: the sum condition forces `facesOfCard K k` to be
nonempty.
