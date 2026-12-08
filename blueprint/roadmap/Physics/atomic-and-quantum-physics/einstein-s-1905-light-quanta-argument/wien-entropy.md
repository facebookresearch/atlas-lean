# Wien Entropy

For positive scalar values `kB`, `h`, `α`, `ν`, `δ`, `E`, `V`, set
`A = α * ν ^ 3`, `ρ = E / (V * δ)` and
`φ(r) = ∫ x in 0..r, -(kB / (h * ν)) * Real.log (x / A)` with Lebesgue measure.
The analytic band-entropy definition is `wienEntropy kB h α ν δ E V = V * δ * φ(ρ)`.
The parameter `δ` is the fixed positive bandwidth.
