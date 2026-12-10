# Flux has Deriv At

Closed-form flux integral. Let `ρ` be continuous on `[0, R]`, and set
`A(y) = ∫₀^y t ρ(t) dt`, `B(y) = ∫₀^y t² ρ(t) dt` and `F(y) = A(y) - B(y)/y`, which is
`∫₀^y t ρ(t) (1 - t/y) dt`. At every interior radius `r ∈ (0, R)`, `F` has derivative
`B(r)/r²`, and `B = m / (4π)`.
