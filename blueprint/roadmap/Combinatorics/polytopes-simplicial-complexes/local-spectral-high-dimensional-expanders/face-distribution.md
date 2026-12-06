# Induced face distribution (downward rule)

Given `probTop : Finset ℕ → ℝ`, the function on
finite sets that sends `τ ∈ facesOfCard K k` to
`(1 / C(d + 1, k)) * ∑ σ ∈ facesOfCard K (d + 1), τ ⊆ σ, probTop σ` and every other finite set to
`0`.

When `K` is a simplicial complex, `probTop` is a probability distribution on its faces with
`d + 1` vertices, and `k ≤ d + 1`, this is the law of a uniformly random `k`-subset of a
`probTop`-random top face, as in the downward sampling of Dinur and Kaufman (FOCS 2017, Section
3.1). Outside that setting the formula need not be a probability law: for `k > d + 1` its total mass
is `0`. Oppenheim's balanced weights are unnormalized, so they are not these probabilities.
