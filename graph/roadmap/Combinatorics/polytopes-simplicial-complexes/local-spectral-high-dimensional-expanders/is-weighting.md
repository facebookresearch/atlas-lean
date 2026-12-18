# Full-support probability distribution on faces with `k` vertices

A function
`prob : Finset ℕ → ℝ` is a weighting of the faces of `K` with `k` vertices when `prob σ = 0` for
`σ ∉ facesOfCard K k`, `prob σ > 0` for `σ ∈ facesOfCard K k`, and
`∑ σ ∈ facesOfCard K k, prob σ = 1`.

If `K` is pure of dimension `d`, a weighting at `k = d + 1` is a top weighting. At lower ranks
the predicate describes any full-support law on that rank, not necessarily the one induced from a
given top law.

## Remarks

**The source's claims beyond the statement above.** Dinur and Kaufman (FOCS 2017, §3.1) take `X` to be
a d-dimensional simplicial complex that is pure, and `D_d` to be some probability distribution over X(d), so a
distribution on the top faces. This predicate applies instead to any real
function at a single rank `k`; when `K` is pure of dimension `d`, a weighting at `k = d + 1` is such
a top distribution, with full support.

A consequence, not part of the definition: the sum condition forces `facesOfCard K k` to be
nonempty.
