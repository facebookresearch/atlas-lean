# Hoeffding's Inequality

**Hoeffding's Inequality** (counting version):
    For `f : Fin M → ℝ` with `|f i| ≤ 1` and `∑ f = 0`, and `ε > 0`:
    The number of `ω : Fin L → Fin M` with `∑_j f(ω j) ≥ ε * L` is at most
    `M^L * exp(-ε² * L / 2)`.
