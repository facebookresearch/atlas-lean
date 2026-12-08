# Circular regression data for one-dimensional LWE

A loss `loss`, a grid likelihood
`gridLikelihood` on integer candidates, iterates `iterates`, a halting predicate `haltsAt` and
an output `output`, such that: the loss is `L(s) = -∑ᵢ cos (angle p bᵢ - (2π/p) aᵢ s)`; the grid
likelihood at `s` is `∏ᵢ gridMass p κ (angle p (aᵢ s)) (angle p bᵢ)`; the grid normalizer at
every location `angle p j` equals its value at `0`; at integer candidates the grid likelihood is
larger exactly when the loss is smaller; the loss is at least `-m`, with equality exactly when
every cosine is `1`; when every error is zero, the loss at `s₀` is `-m`; the iterates start at
`initial` and satisfy `s_{t+1} = s_t + η (2π/p) ∑ᵢ aᵢ sin (angle p bᵢ - (2π/p) aᵢ s_t)`;
`haltsAt t` holds exactly when `t` is the first step whose loss is at most `-m + ε`; and `output
t` is the integer in `(s_t - 1/2, s_t + 1/2]`.
