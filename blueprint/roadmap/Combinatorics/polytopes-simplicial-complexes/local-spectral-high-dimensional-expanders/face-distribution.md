# Induced face distribution (downward rule)

Given a top distribution `probTop` on the
`d`-faces of `K`, the induced distribution on faces with `k` vertices (dimension `k - 1`) sends
`τ ∈ facesOfCard K k` to `(1 / ((d+1).choose k)) * ∑ σ ∈ X(d), τ ⊆ σ, probTop σ`, and every
other finite set to `0`. This is the law of a uniformly random `k`-subset of a `probTop`-random
`d`-face.
