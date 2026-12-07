# Standardized index of association as a ratio of mean covariance to mean variance

For a
sample `x : Fin n → Fin l → α` of `n` haploid isolates typed at `l` loci with `V_e ≠ 0`, where
`V_e = ∑_j h_j * (1 - h_j)` and `h_j` is the unbiased gene diversity at locus `j`, let
`Cov(D_j, D_k)` be the covariance over the `M = n.choose 2` unordered pairs of distinct isolates,
with divisor `M`, of the indicators `D_j` and `D_k` that the pair differs at loci `j` and `k`, and
let `V_D` be the variance over the pairs, with divisor `M`, of the number of loci at which the pair
differs. Then:

* the unstandardized index is `V_D / V_e - 1 = (∑_j ∑_{k ≠ j} Cov(D_j, D_k)) / V_e`;
* the standardized index `I_A^S = (V_D / V_e - 1) / (l - 1)` is the mean of the `l * (l - 1)`
  covariances `Cov(D_j, D_k)`, `j ≠ k`, divided by the mean `V_e / l` of the `l` variances
  `h_j * (1 - h_j)`: `I_A^S = ((∑_j ∑_{k ≠ j} Cov(D_j, D_k)) / (l * (l - 1))) / (V_e / l)`;
* if `Cov(D_j, D_k) = 0` whenever `j ≠ k`, then `I_A^S = 0`;
* if `l ≥ 2`, then `I_A^S > 0` exactly when `∑_j ∑_{k ≠ j} Cov(D_j, D_k) > 0`.

For `l = 1` both sides of the second identity are `0`, by the convention `t / 0 = 0`. The index
`I_A = V_D / V_e - 1` is that of Maynard Smith et al. (1993, Eq. 3), with their
`h_j = 1 - ∑_i p_ij ^ 2`, without the factor `n / (n - 1)`, in `V_e`; they note that it has
expected value zero if there is no association between loci. The LIAN 3.7 documentation
(§4.2.1) divides it by `l - 1` because it scales with `l - 1`, which it cites to Hudson (1994).
