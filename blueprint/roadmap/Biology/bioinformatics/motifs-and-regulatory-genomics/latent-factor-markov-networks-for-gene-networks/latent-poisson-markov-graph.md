# Markov graph of the latent-factor Poisson model

Let `V` be a finite linearly ordered
set of genes, `θ : V → ℝ` intercepts and `U`, `W` latent factors with `θ_st = u_sᵀ Wᵀ W u_t ≤ 0`
for all `s ≠ t`, and let `P` be the joint law of the Poisson Markov network with these weights
(`joint`). For distinct genes `s` and `t`, `X_s` and `X_t` are conditionally independent given
all other genes under `P` (`CondIndepGivenRest`) iff `θ_st = 0`. Hence `P` is pairwise Markov
with respect to a simple graph `G` (`PairwiseMarkovMeasure`) iff `markovGraph Θ ≤ G`, where
`Θ = (θ_st)` is the matrix of edge weights (`edgeWeights U W`) and `s` and `t` are adjacent in
`markovGraph Θ` iff `s ≠ t` and `θ_st ≠ 0`: the Markov graph of `P` is `{(s, t) : θ_st ≠ 0}`.

## Sources

- M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse distributions", *Bioinformatics* 31(12) (2015), i230–i239, Sections 3.1.1 and 3.2, Eq. (4); E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models via generalized linear models", *Advances in Neural Information Processing Systems* 25 (2012), Section 2, Eq. (9).
