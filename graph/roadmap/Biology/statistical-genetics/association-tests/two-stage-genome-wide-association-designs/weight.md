# Marginal weights for the SNP distance-covariance test

For genotype probabilities
$p_0,p_1,p_2$ the discrete metric uses $s=(1-\sum_j p_j^2)/2$ and $c=3$. The Euclidean metric
uses $s=p_0(1-p_0)+p_2(1-p_2)$ and $c=4$. The weights are $s\pm\sqrt{s^2-cp_0p_1p_2}$,
with the plus sign at index zero. The formula extends to arbitrary real inputs by taking the
square root of a negative number to be zero.

## Sources

- [F. Castro-Prado et al., *Testing for genetic interactions in complex disease with distance correlation* (arXiv:2012.05285v3, §§3.1–3.2, Theorems 3.1–3.2 and Corollary 3.3)](<https://arxiv.org/abs/2012.05285v3>) (not read; unverified).
