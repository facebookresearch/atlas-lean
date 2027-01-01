# Estimation error of the projection onto the latent coefficients

Fix a regular exponential
family `F`, the numbers `d` of covariates and `r` of confounders, constants `C > 1` and `ν > 0`, and
a deterministic sequence `ι_n → 1`. For all large `n` and `p` (both at least some `N₀`) let a sample
of size `n` with `p` genes satisfy the sampling model (`IsConfoundedSample`) and Assumptions 1–3
with the constants `C` and `ν` and the probability `ι_n`. Let step 1 of GCATE give `(F̂, Ŵ₀, Γ̂₀)`,
feasible for problem (3.4) (`IsJointMLEFeasible`), with `L(X F̂ᵀ + Ŵ₀ Γ̂₀ᵀ) ≤ L(Θ*)` (`negLogLik`)
whenever `Θ* ∈ R_C^(n×p)`, the property of the step-1 estimate that Theorem 2 uses, and let step 2
give `Γ̂ = √p V Σ^(1/2)` (`latentCoefEstimate`) from a condensed singular value decomposition
`Ŵ₀ Γ̂₀ᵀ = √(n p) U Σ Vᵀ` (`IsCondensedSVD`). Then, as `n, p → ∞`,
`‖P_Γ̂ - P_Γ*‖_op = O_P((n ∧ p)^(-1/2))`: for every `ε > 0` there are `K` and `N` such that,
whenever `n, p ≥ N`, the bound with constant `K` fails with probability at most `ε`. Here
`‖·‖_op` is the spectral norm (`Matrix.Norms.L2Operator`), `P_A = A (Aᵀ A)⁻¹ Aᵀ` the hat matrix
(`hatMatrix`), and probabilities of events are outer measures. The hypotheses are only required for
`n, p ≥ N₀`, since Assumptions 1 and 3 and the decomposition need `p ≥ r` and `n ≥ r`.

Theorem 3 of the source also bounds the entries,
`max_(i,j) |(P_Γ̂ - P_Γ*)_ij| = O_P(√(1 / (p² (n ∧ p))))`. That part is not stated here: it is false
under these hypotheses, which ask only that step 1 fit at least as well as the truth. Take
`d = r = 1`, `n = p`, unit Gaussian noise, `C = ν = 2`, independent random signs `x_i` and `w_i`,
`B = 0`, `D = 0` and `γ_j = 1` for every `j`. Let step 1 fit the genes `2, …, p` by least squares on
`x` and the residual `w̃` of `w` on `x`, and give gene 1 its true coefficient on `x` but the loading
`3/2` instead of `1` on `w̃`; where this is not feasible or fits worse than the truth, let it return
the truth. The least-squares fit gains more likelihood than gene 1 loses with probability tending to
`1`, and then `(P_Γ̂ - P_Γ*)_11` is close to `5 / (4 p)`, not of order `p^(-3/2)`.

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Section 3.2, Theorem 3 (its operator-norm part), and Appendix C.
