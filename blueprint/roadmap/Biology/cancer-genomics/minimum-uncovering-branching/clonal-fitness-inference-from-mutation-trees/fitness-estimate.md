# Fitness Estimate

The ancestral fitness estimate `f_i = 1 - θ ∑_j log((ε/(1-ε)) a_{p_j}/a_j) / (n - μ_j + 1)`,
summed over the non-normal ancestors `j` of `i` (`i` included), where `μ_j` is the position of `j`
and `p_j` its parent; the normal clone gets `1`. Skums, Tsyvina and Zelikovsky (2019, Eq. (8))
define it for `θ > 0`, `0 < ε < 1`, positive abundances and an order agreeing with the tree;
elsewhere `log x` means `log |x|`, `log 0 = 0` and `x / 0 = 0`.
