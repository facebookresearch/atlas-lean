# Both players insisting blindly is a Nash equilibrium exactly when `(1 - p₂₁) (T - R) ≤ p₁₂ (S - R)`

**Both players insisting blindly is a Nash equilibrium exactly when
`(1 - p₂₁) (T - R) ≤ p₁₂ (S - R)`.** Write `(s₁; s₂; s₃)` for the strategy `⟨s₁, s₂, s₃⟩`. In
`game R S T P p q` player 1 sees the partner's choice with probability `p = p₁₂` and player 2
with probability `q = p₂₁`. Let `p, q ≥ 0`, `p + q ≤ 1` and `p ≤ q`, and let the payoffs satisfy
`S > T > R` and `S > P`. Then both players playing `(1; 0; 1)` is a Nash equilibrium
(`StrategicGame.IsNash`) if and only if `(1 - q) (T - R) ≤ p (S - R)`, that is, when the source's
condition (6), `p (S - R) ≤ (1 - q) (T - R)`, fails or holds with equality.

This is our derivation from the source's equation (1), not a statement of the source:
Proposition 4 of Unakafov et al. (2020) gives this equilibrium only when (6) fails, and when (6)
holds it presents the other listed equilibria as the only ones.
