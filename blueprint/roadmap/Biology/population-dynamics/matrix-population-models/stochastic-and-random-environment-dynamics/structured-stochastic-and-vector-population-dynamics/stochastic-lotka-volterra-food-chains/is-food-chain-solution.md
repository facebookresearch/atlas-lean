# Is Food Chain Solution

Weak solution of the food-chain SDE (1.2) from `x`, in integrated-log form:
jointly measurable, starting at `x`, strictly positive with continuous paths,
and almost surely `log Xᵢ(t) = log xᵢ + ∫₀ᵗ (fᵢ(X(s)) - σ_{ii}/2) ds + Eᵢ(t)`,
with `Eᵢ(t) = ∑ₖ Γₖᵢ(Bₖ(t) - Bₖ(0))`. This is (1.2) by Itô's formula
(Remark 2.2 of the source).
