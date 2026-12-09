# Joint law of the latent-factor Poisson model

Let `V` be a finite linearly ordered set
of genes, `θ : V → ℝ` intercepts and `U`, `W` latent factors, with `θ_st = u_sᵀ Wᵀ W u_t`.
1. The weight `exp(∑_s θ_s x_s + ∑_{s<t} θ_st x_s x_t − ∑_s log x_s!)` of the Poisson Markov
   network (`weight`) is summable over `ℕ^V` iff `θ_st ≤ 0` for all `s ≠ t`.
2. Some probability mass function `P` on `ℕ^V` has the model's node laws as its conditionals —
   for every gene `s` and counts `x` whose event `{y | y t = x t for all t ≠ s}` has positive
   probability, the law of `X_s` under `P` conditioned on that event is `nodeLaw θ U W s x` —
   iff `θ_st ≤ 0` for all `s ≠ t`.
3. When the weight is summable, its normalization (`joint`) has the node laws as its
   conditionals, given every `x`, and it is the only such `P`.

## Sources

- M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse distributions", *Bioinformatics* 31(12) (2015), i230–i239, Sections 3.3–3.4, for the node laws only: the restriction to `θ_st ≤ 0` is not theirs, as their Section 3.4 states that the node conditionals define a global distribution, with no restriction. E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models via generalized linear models", *Advances in Neural Information Processing Systems* 25 (2012), Section 2: `A(θ) < ∞` implies `θ_st ≤ 0` for the Poisson graphical model, and Proposition 1, the joint law that the node conditionals specify.
