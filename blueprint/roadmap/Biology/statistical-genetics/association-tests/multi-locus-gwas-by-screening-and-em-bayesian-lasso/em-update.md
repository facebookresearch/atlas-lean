# EM update

One plug-in EM update at residual variance `s` and locus variances `tₖ`. With
`V = ∑ₖ tₖ Zₖ Zₖᵀ + s I`, it returns the GLS fixed effects `b = (Xᵀ V⁻¹ X)⁻¹ Xᵀ V⁻¹ y`, the
residual variance `(1/n) (y − Xb)ᵀ [(y − Xb) − ∑ₖ Zₖ aₖ]` with `aₖ = tₖ Zₖᵀ V⁻¹ (y − Xb)`, and
for each locus the M-step maximizers for the second moment `∑ᵢ aₖᵢ² + tr Cₖ` with
`Cₖ = tₖ I − tₖ² Zₖᵀ V⁻¹ Zₖ`.
