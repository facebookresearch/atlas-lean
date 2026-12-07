# Ridge Loss

The ridge loss of the latent factor mixed model with ridge parameter `lam`:
`‖Y - W - X Bᵀ‖² + lam ‖B‖²` (Frobenius norms) for an `n × p` response matrix `Y`, an `n × d`
matrix `X` of primary variables, an `n × p` latent matrix `W` and `p × d` effect sizes `B`.
