# Jump PMF

The law of the state after the next firing: reaction `k` is selected with probability
`λ k x θ / λ₀ x θ` and its successor is `x + ζ k`. A firing may leave the state unchanged.
At zero total rate the kernel is `PMF.pure x`, for the fictitious absorbing-state steps.
For invalid negative rates it also returns `PMF.pure x`; `hlam` excludes that case.
