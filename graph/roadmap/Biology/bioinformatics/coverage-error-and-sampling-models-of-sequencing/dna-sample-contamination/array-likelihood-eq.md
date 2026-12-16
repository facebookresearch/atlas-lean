# Equation 1 as the source writes it

The likelihood with array genotypes of the target
keeps the sum over the genotyping-error indicator `εᵢ` inside the product over sites, alongside the
sums over the two genotypes:

`L(α) = ∏ᵢ ∑_{εᵢ} ∑_{g₁} ∑_{g₂} {∏ⱼ ∑ₑ [(1 - α) P(bᵢⱼ | g₁, e) + α P(bᵢⱼ | g₂, e)] P(eᵢⱼ = e)}
P(g₂) P(g₁ | εᵢ; Gᵢ) P(εᵢ)`.
