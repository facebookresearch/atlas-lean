# Normal Tail Estimate

`normalTailEstimate n D x σ = 2 * #(lagWindow n D) * (1 - halfNormalCDF (x * √n / σ))`, the
full-horizon normal plug-in for the Boole sum (Durno et al., Theorem 4). It replaces *each*
signed cell tail by `1 - G(x √n / σ)`.
