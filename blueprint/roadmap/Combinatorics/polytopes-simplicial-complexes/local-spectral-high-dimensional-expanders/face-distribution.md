# Induced face distribution (downward rule)

Given `probTop : Finset ℕ → ℝ`, the function on
finite sets that sends `τ ∈ facesOfCard K k` to
`(1 / C(d + 1, k)) * ∑ σ ∈ facesOfCard K (d + 1), τ ⊆ σ, probTop σ` and every other finite set to
`0`.

## Remarks

Dinur and Kaufman (FOCS 2017, Section 3.1) start from a pure complex of dimension `d` with a
probability distribution on its top faces, and sample a lower face by drawing a top face from that
distribution and then deleting vertices at random. When `K` is a simplicial complex, `probTop` is a
probability distribution on its faces with `d + 1` vertices and `k ≤ d + 1`, the formula above is
the law of a uniformly random `k`-subset of a `probTop`-random top face; unlike the source, this
needs no purity.

Outside that setting the formula need not be a probability law: for `k > d + 1` its total mass is
`0`. Oppenheim's balanced weights are unnormalized, so they are not these probabilities.
