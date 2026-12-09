# The variational equations

For every `v ∈ V` with weak gradient `Dv` (`IsH1Pair`) and
almost every `t ∈ (0, T)`, with all integrals over `Ω`, `∇` the witnesses `dx (1,0)`, `dx (0,1)`
(`CylField.gradDot`) and `∂ₜ` the witnesses `dt`:
* `∫ ∂ₜφ v + ∫ ∇μ · ∇v - χ_φ ∫ ∇n · ∇v = -m ∫ φ v + ∫ h(φ) v`;
* `∫ ∇φ · ∇v + ∫ F'(φ) v = ∫ μ v`;
* `∫ ∂ₜa v + ∫ ∇a · ∇v - χ_a ∫ a ∇σ · ∇v = ∫ (a - a² + u) v`;
* `∫ ∂ₜn v + ∫ ∇n · ∇v - χ_φ ∫ φ v = ∫ (c_φ φ + c_n n + c_σ σ + c₀) v`;
* `∫ ∂ₜσ v + ∫ ∇σ · ∇v = ∫ ((1 - σ) + a (χ_a - σ)) v`.

## Sources

- P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.22)–(2.26).
