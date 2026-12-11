# The direct effects are asymptotically identified by the second moments

Take two sequences
of models with loadings `Γ_(i,p)`, symmetric latent covariances `Σ_(i,p)`, direct effects `B_(i,p)`
and projection coefficients `D_(i,p)`, `i = 1, 2`, that have, for every `p`, the same residual
covariance `Γ_(1,p) Σ_(1,p) Γ_(1,p)ᵀ = Γ_(2,p) Σ_(2,p) Γ_(2,p)ᵀ` (`secondMoment_latentComponent`)
and the same confounded coefficient `B_(1,p) + Γ_(1,p) D_(1,p) = B_(2,p) + Γ_(2,p) D_(2,p)`, the
regression coefficient of `θ` on `x` (`regressionCoef_naturalParam`). Here `θ` is itself
determined by `A'(θ)` (`MathlibExt.Probability.RegularExpFamily.injOn_deriv_logPartition`), which
the source identifies with the conditional mean of the expression. Let `S_p` denote the common
residual covariance and suppose that, for a sequence `τ_p ≥ c > 0` and a constant `M`:

* `λ_r(S_p) ≥ τ_p` eventually, where `λ_r` is the `r`-th largest eigenvalue
  (`Matrix.sortedEigenvalue`);
* `(S_p)_jj ≤ M` for every gene `j`, eventually;
* `‖B_(i,p,ℓ)‖₁ = o(τ_p)` for each column `ℓ` and both `i = 1, 2`.

Then, eventually, `P_Γ(1,p) = P_Γ(2,p)` (`hatMatrix`), and `B_(1,p) - B_(2,p) → 0` entrywise: for
every `ε > 0`, eventually every entry has absolute value at most `ε`.

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Section 2.1, Proposition 1 ("P_Γ and B can be identified from the first two moments of x, y asymptotically") and Appendix A.
