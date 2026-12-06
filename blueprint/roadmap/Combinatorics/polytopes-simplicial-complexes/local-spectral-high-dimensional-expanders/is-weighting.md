# Full-support probability distribution on faces with `k` vertices

A function
`prob : Finset ℕ → ℝ` is a weighting of the faces of `K` with `k` vertices when `prob σ = 0` for
`σ ∉ facesOfCard K k`, `prob σ > 0` for `σ ∈ facesOfCard K k`, and
`∑ σ ∈ facesOfCard K k, prob σ = 1`.

If `K` is pure of dimension `d`, a weighting at `k = d + 1` is a top weighting. At lower ranks
the predicate describes any full-support law on that rank, not necessarily the one induced from a
given top law. Dinur and Kaufman (FOCS 2017, Section 3.1) start from a pure complex with a
probability distribution on its top faces; here the predicate applies to any real function at a
single rank.

Remark (a consequence, not part of the definition): the sum condition forces `facesOfCard K k`
to be nonempty.
