# Is Dirichlet Intensity

`u` is a nonnegative measurable function, integrable on `Ω` and zero on the boundary of `Ω`,
that solves `-div (α u) + Δu - μu = -birthRate · source` with zero boundary values in transposition
form: for every `C²` function `h` with compact support that vanishes on the boundary of `Ω`, the
function `u (∇h · α + Δh - μh)` is integrable on `Ω` and
`∫_Ω u (∇h · α + Δh - μh) = -birthRate ∫ h d(source)`, where `Δh = divergence (grad h)` is the
Laplacian. Testing against such `h` encodes the homogeneous Dirichlet condition without requiring
`u` or the source to be differentiable. For a source density `f` the right side is
`-birthRate ∫_Ω f h`; for a point mass at `z` it is `-birthRate · h z`.
