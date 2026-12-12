# Debiased Deviance

For a specification `s` and a log-likelihood `ℓ`, the de-biased deviance difference
$2(\ell(\theta_f) - \ell(\theta_r)) - B_r + B_f$ of a full-model parameter $\theta_f$ (`θf`) and a
reduced-model parameter $\theta_r$ (`θr`), given by its nuisance coordinates with the
cross-coefficients from `s.source` to `s.target` set to zero: $B_f$ is the regularization bias of
`ℓ` at `θf`, and the reduced bias $B_r$ is the regularization bias at `θr` of `ℓ` restricted to the
reduced model, so it uses derivatives in the free nuisance coordinates.
