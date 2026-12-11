# Log-linear mean model of RNA-seq counts

**Log-linear mean model of RNA-seq counts** (Gerard 2020, Eq. (1)). The `G × N` matrix of
log2 means `Θ = μ 1_Nᵀ + B₁ X₁ᵀ + A Zᵀ + Ω`, with gene intercepts `μ`, a design `X₁` (`N × P₁`)
with coefficients `B₁` (`G × P₁`), surrogate variables `Z` (`N × K`) with coefficients `A`
(`G × K`), and unwanted variation `Ω` (`G × N`). In Eq. (1) the count of gene `g` in sample `n`
has mean `2 ^ Θ g n`.
