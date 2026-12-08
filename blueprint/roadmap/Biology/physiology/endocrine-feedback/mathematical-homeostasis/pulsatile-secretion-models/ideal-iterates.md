# Ideal Iterates

Rate and input sequences `θ` and `u` follow the ideal coordinate-descent steps for
`J(η, v) = (1/2) * ∑ r, (y r - (Aη*y₀ + Bη*v) r)^2 + lam * ∑ j, |v j|^p`, with `Aη*y₀ + Bη*v`
the mean series of `initialResponse` and `inputResponse`: `θ 0` is feasible
(`θ₁ > θ₂ ≥ 0` and `4*θ₂ ≤ θ₁`), `u 0` is nonnegative, and for every `l`, `u (l+1)` minimizes
`J(θ l, ·)` over nonnegative inputs and `θ (l+1)` minimizes `J(·, u (l+1))` over feasible rates.
No assertion is made that such sequences exist.
