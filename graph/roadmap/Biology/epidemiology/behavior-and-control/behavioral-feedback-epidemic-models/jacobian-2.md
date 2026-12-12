# Jacobian of the normalized SIR model

The matrix of partial derivatives of
`(I, S) ↦ (R₀ S I - I, -R₀ S I - ρ S + ρ)` at `(I, S)`, with rows the two rates and columns
the variables `I` and `S` (`hasDerivAt_jacobian`).

## Sources

- Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, focus condition (4).
