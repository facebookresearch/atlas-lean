# Solution of the reduced adaptive-contact-rate SIR model

For a contact-rate response `g`,
a perceived-severity response `h`, a frozen infection coefficient `cs` (the product `c S` of the
full model), a removal rate `γ`, an adaptation speed `α` and a perception parameter `u`, the
infectives and the contact rate `(I, β)` satisfy `I' = (cs β - γ) I` and
`β' = -α (g(β) - h(u I))` at every time `t ≥ 0`, with two-sided derivatives (also at `t = 0`).

## Sources

- Al-Radhawi, Sadeghi and Sontag, arXiv:2103.08488v2, Section III.A, (6).
