# Iterated kernels

`iterKernel 0 = k₀` and
`iterKernel (n+1) x ξ = ∫ k₀(x, η) (iterKernel n η ξ) Φ(dη)`. This is `0`-indexed:
`iterKernel n` is the source's `k^{n+1}`.
