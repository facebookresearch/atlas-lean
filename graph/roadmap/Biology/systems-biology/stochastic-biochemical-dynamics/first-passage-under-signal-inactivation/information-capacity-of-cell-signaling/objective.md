# Objective

The variational objective in nats, `J(p, Q) = -∑ᵢ pᵢ ln pᵢ - ∑ᵢ pᵢ Lᵢ(Q)`, where
`Lᵢ(Q) ∈ [0, ∞]` is the log loss of `Q` under dose `i` (`logLoss`). The first sum is real and the
second lies in `[0, ∞]` with `0 · ∞ = 0`, so a zero input weight annihilates an infinite loss and
`J` takes values in `[-∞, ∞)`.
