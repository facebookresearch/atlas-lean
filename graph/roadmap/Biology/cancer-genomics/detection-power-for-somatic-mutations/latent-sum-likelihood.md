# Latent Sum Likelihood

The sum over all latent configurations `c = (c^h, c^t) : LatentConfig k l` (there are
`4 ^ (k + l)`, `card_latentConfig`) of the product of the per-read joint likelihoods,
`∑_c (∏ᵢ healthyJoint q₁ (Z^h_i) θh β (c^h_i)) (∏ⱼ tumourJoint q₁ α (Z^t_j) θh θc β (c^t_j))`:
the marginal likelihood of the data when the read pairs and their latent pairs are conditionally
independent given `(θh, θc, β)`.
