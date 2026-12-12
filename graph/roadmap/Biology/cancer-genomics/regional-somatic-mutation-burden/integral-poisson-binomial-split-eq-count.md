# The count allocated to a set of mutations has the model's law

In Dig's graphical model,
given the regional rate `λ ~ rateLaw μ σsq`, the region carries a Poisson number `X ~ Po(C λ)` of
mutations, and the number of them that fall in `I` is binomial, `Bin(X, s)`: the law of that number
and of the rest is `poissonBinomialSplit (C λ) s`. For `C ≥ 0` and `s = ∑_{i ∈ I} p i`, the
integral over the rate law of the probability that `k` of the mutations fall in `I` is
`countPMF μ σsq C p I k`; for `μ, σsq > 0` it is the marginal probability.
