# Positive edge weights in the latent-factor Poisson model

The factorization allows
positive weights between distinct genes: for every type `V` of genes and every rank `r ≥ 1` there
are latent factors `U : Matrix (Fin r) V ℝ` and `W` with `θ_st = u_sᵀ Wᵀ W u_t = 1` for all genes
`s` and `t`. For two genes `0` and `1` (the genes `1` and `2` when numbered from `1`), latent
factors `U : Matrix (Fin r) (Fin 2) ℝ` and `W` with `θ_01 = 1`, and zero intercepts, give the
Poisson Markov network weight `e^{n²} / (n!)²` at the counts `(n, n)`; these weights tend to
infinity, so they do not tend to zero, and the weight is not summable.

## Sources

- E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models via generalized linear models", *Advances in Neural Information Processing Systems* 25 (2012), Section 2 (normalizability of the Poisson graphical model), for the latent-factor weights of M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse distributions", *Bioinformatics* 31(12) (2015), i230–i239, Section 3.3.
