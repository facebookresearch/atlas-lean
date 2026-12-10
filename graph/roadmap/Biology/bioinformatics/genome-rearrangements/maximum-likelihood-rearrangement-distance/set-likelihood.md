# Likelihood of reaching a set of genome arrangements

For `a : G`, `X ⊆ G` and `μ ≥ 0`,
`setLikelihood S a X μ` is `∑_{i ≥ 0} e^{-μ} μ^i / i! · α_i(a, X) / n^i`, with `n = |S|`, where
`α_i(a, X)` is the number of words `(s₁, …, sᵢ) ∈ Sⁱ` with `a s₁ ⋯ sᵢ ∈ X`: the walks of length `i`
from `a` that end in `X`. With `a = 1` it is the source's `L(μ | X)` of Section 6; the source
composes permutations the other way, so its coset `g D` of a genome free to rotate is the coset
`D g` of the products here. It is a `tsum`, which is `0` for a family that is not summable, read
with `x / 0 = 0`.

## Sources

- S. Serdoz, A. Egri-Nagy, J. Sumner, B. R. Holland, P. D. Jarvis, M. M. Tanaka and A. R. Francis, "Maximum likelihood estimates of pairwise rearrangement distances", Journal of Theoretical Biology 423 (2017), 31–40, doi:10.1016/j.jtbi.2017.04.015; arXiv:1602.03962v3, Section 6.
