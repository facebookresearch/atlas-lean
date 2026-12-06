# Vector Field

The ribosome flow vector field. Coordinate `i : Fin n` represents site `i.val + 1`;
`rates 0` is initiation and `rates (Fin.last n)` is exit. The boundary occupancies are
`x₀ = 1` and `xₙ₊₁ = 0`, so incoming flow at the first site is `λ₀ (1 - x₁)`
and outgoing flow at the last site is `λₙ xₙ`.
