# A sample from the confounded GLM

On a probability space `(Ω, μ)`: the design `X`, the
latent factors `W` and the responses `Y` are measurable; the rows `(x_i, w_i)` are independent and
identically distributed; each `w_i` is orthogonal to `x_i` (`E[w xᵀ] = 0`, that is
`E[x_ia w_ib] = 0`), which makes `D` the projection coefficient `E[z xᵀ] E[x xᵀ]⁻¹` of the
confounders `z_i = D x_i + w_i` on `x_i` when the entries of `x_i x_iᵀ` and `w_i x_iᵀ` are
integrable and `E[x_i x_iᵀ]` is invertible; and given `(X, W)` the responses are independent with
`y_ij` distributed as `F.law θ*_ij` for `Θ* = trueNaturalParam X W B Γ D`: almost surely, the
regular conditional distribution of `Y` given `(X, W)` (`ProbabilityTheory.condDistrib`) is that
product law. The definition does not force `Θ*` into the domain; Assumption 1 bounds the
probability that `Θ*` leaves `R_C`.

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Sections 2.1 and 2.2.
