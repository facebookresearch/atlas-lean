# Transition Image

The image `transitionImage f n k ≤ A n` of the composite
`f n ∘ f (n + 1) ∘ ⋯ ∘ f (n + k - 1) : A (n + k) → A n` of `k` transition maps of the tower
`(A n, f n)`, defined by recursion on `k`: it is all of `A n` for `k = 0`, and the image under `f n`
of `transitionImage f (n + 1) k` for `k + 1`.
