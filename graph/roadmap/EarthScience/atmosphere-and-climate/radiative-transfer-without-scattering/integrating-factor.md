# Integrating-factor identity for absorption-only radiative transfer

Let the absorption coefficient `κ` and the source `j` be continuous, and let the intensity `I`
be differentiable at every real `t` with `I'(t) = -κ(t) I(t) + j(t)` and `I(0) = I0`. With the
integrating factor `μ(s) = exp(∫₀ˢ κ(x) dx)`, for every real `L`,
`μ(L) I(L) = I0 + ∫₀ᴸ μ(s) j(s) ds`.
