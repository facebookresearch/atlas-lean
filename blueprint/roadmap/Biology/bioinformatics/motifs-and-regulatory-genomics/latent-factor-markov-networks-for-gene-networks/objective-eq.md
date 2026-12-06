# Nodewise Poisson losses of the latent-factor model

Let `V` be a finite set of genes,
`θ : V → ℝ`, `α, λ : ℝ`, observations `x : Fin n → V → ℕ`, and latent factors `U`, `W`. Write
`η_{s,i} = θ_s + ∑_{t ≠ s} θ_st x^{(i)}_t` with `θ_st = u_sᵀ Wᵀ W u_t`. For every `(U, W)`, each
conditional probability `P(X_s = x^{(i)}_s | X_t = x^{(i)}_t, t ≠ s)` of the model is positive,
and the penalized objective (`objective`) is the sum over genes of the univariate Poisson
regression losses plus the penalty:

$$\sum_{s} \frac{1}{n} \sum_{i} \big(e^{\eta_{s,i}} - x^{(i)}_s \eta_{s,i} + \log x^{(i)}_s!\big)
  + \alpha\big(\mathrm{Reg}(U) + \mathrm{Reg}(W)\big).$$

## Sources

- M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse distributions", *Bioinformatics* 31(12) (2015), i230–i239, Section 3.4, Eqs. (8) and (9) (with the node-wise terms `θ_s` kept).
