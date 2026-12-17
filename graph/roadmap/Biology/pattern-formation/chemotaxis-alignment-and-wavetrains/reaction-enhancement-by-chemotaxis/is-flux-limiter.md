# Is Flux Limiter

Flux limiter `Ψ : R+ → R+`: smooth and non-decreasing on `[0, ∞)`, vanishing at `0`,
linear `Ψ(z) = χz` on `[0, β - δ]` for some buffer `0 < δ < β`, bounded below by `χz` on the
buffer interval `(β - δ, β)`, and saturated `Ψ(z) = v0` on `[β, ∞)`, with `χβ = v0`. An, Kiselev
and Yao take `Ψ` smooth across the buffer with `δ ≪ β` ((1.4)).

Consequently `Ψ(z) ≥ min(χz, v0)` for `z ≥ 0`, by the linear, buffer and saturated ranges.
