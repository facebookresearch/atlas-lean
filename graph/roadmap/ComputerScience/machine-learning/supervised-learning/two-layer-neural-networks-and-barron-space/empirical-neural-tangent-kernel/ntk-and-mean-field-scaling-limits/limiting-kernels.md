# Limiting Kernels

At index `l`, the pair consists of the covariance `Σ⁽ˡ⁺¹⁾` and NTK `Θ∞⁽ˡ⁺¹⁾`.
Both start at `K x y = (∑ j, x j * y j) / d + β ^ 2` at index zero.
Given the preceding pair `(Σ, Θ)`, the next covariance is
`S x y = E[σ(u) * σ(v)] + β ^ 2`, and the next NTK is
`Θ x y * E[deriv σ(u) * deriv σ(v)] + S x y`, with `(u, v)` distributed according to
`gaussianPair Σ x y`. Thus index `L` gives the output-level limiting kernels.
