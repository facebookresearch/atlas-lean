# γ-centroid RNA secondary structures by thresholding base-pair probabilities

Let `E` be a
structure ensemble of a sequence `s` (`SparseSankoff.Ensemble pair m s ℝ`): nonnegative weights
`E.weight P` on finitely many secondary structures `P` of `s` (`Nussinov.IsStructure pair m s`),
of positive total weight `Z`, so that `P` has probability `E.weight P / Z` and the pair `(i, j)`
has the base-pair probability `E.pairProb (i, j)`, the probability of the structures containing it.
Represent a set of pairs by its binary vector over the ordered pairs of positions of `s`, which is
`1` exactly at its pairs, and give each binary vector the probability of the structures of `E` it
represents (`structurePosterior`). Let `0 ≤ γ ≤ 1` and let `T` be the set of ordered pairs
`(i, j)` of positions of `s` with base-pair probability greater than `1 / (γ + 1)`. Then `T` is a
secondary structure; its vector is a γ-centroid estimator (`IsGammaCentroidEstimator`) over the
vectors of all secondary structures of `s`; and if no ordered pair of positions has base-pair
probability exactly `1 / (γ + 1)`, every secondary structure whose vector is a γ-centroid estimator
equals `T`. McCaskill's product-weight ensemble (`SparseSankoff.ofWeight`, whose structures are
weighted by products of nonnegative base-pair weights) and the Boltzmann ensemble of a loop energy
model (`SparseSankoff.boltzmann`) have positive total weight (`sum_weight_ofWeight_pos`,
`sum_weight_boltzmann_pos`).

The source's version: Hamada et al. take `γ ∈ [0, 1]` and a probability distribution (from the
McCaskill, SCFG or CONTRAfold model) on all pseudoknot-free secondary structures of the sequence,
whose base pairs `(i, j)`, `i < j`, need not be complementary; those structures are the case of
`Nussinov.IsStructure` where `pair` relates every two bases and `m = 0`.

## Sources

- M. Hamada, H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in bioinformatics*, PLoS ONE 6 (2011), e16450, Appendix, "Secondary structure prediction of an RNA sequence (Problem 2)", Property 6, from Corollary 1; the uniqueness clause is derived here.
