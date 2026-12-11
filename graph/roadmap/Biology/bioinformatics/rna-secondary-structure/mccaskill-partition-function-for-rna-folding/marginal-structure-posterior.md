# Marginals of an RNA structure ensemble are its base-pair probabilities

Let `E` be a
structure ensemble of a sequence `s` (`SparseSankoff.Ensemble pair m s ℝ`), with weights
`E.weight P` on the secondary structures `P` of its support and total weight
`Z = ∑_P E.weight P`. Index binary vectors by the ordered pairs `(i, j)` of positions of `s`
(`i, j < |s|`), and give each binary vector `y` the weight
`π(y) = (∑_{P : vector of P = y} E.weight P) / Z`, where the vector of `P` is `1` exactly at the
pairs of `P` and `x/0` is read as `0`. Then for every ordered pair `(i, j)` of positions of `s`,
the marginal weight `∑_{y : y (i, j) = 1} π(y)` equals
`E.pairProb (i, j) = (∑_{P ∋ (i, j)} E.weight P) / Z`, so both are `0` when `Z = 0`; when `Z > 0`
this is the base-pair probability of `(i, j)`, the probability that a structure of `E` contains it.
For McCaskill's product-weight ensemble (`SparseSankoff.ofWeight`), whose structures are weighted
by products of nonnegative base-pair weights, the base-pair probabilities are
`PartitionFunction.pairProb` (`SparseSankoff.pairProb_ofWeight`).

The source's version: Hamada et al. take a probability distribution `p⁽ˢ⁾(θ | x)` (from the
McCaskill, SCFG or CONTRAfold model) on the pseudoknot-free secondary structures of `x`, whose
marginal `p_ij = ∑_θ I(θ_ij = 1) p⁽ˢ⁾(θ | x)` at a base pair `(i, j)`, `i < j`, is the
base-pairing probability.

## Sources

- M. Hamada, H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in bioinformatics*, PLoS ONE 6 (2011), e16450, Eq. (7) and Appendix, "Secondary structure prediction of an RNA sequence (Problem 2)" (the marginalized probability is the base-pairing probability).
