# Cost of an infusion schedule

For the infusion rate `I` and the tumour density `p`,
`J = ∫₀ᵀ [α ∫_{ℝᴺ} p(t, x) dx + β I(t)²] dt + γ ∫_{ℝᴺ} p(T, x) dx` (the source's (4)): the
cumulative tumour burden, the toxicity of the infusion and the final tumour size. Evaluated at the
state `p` of `I` (`Model.IsState`) it is the objective `J(I)`.
