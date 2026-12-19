# Both players accommodating blindly is never a Nash equilibrium

Write `(s₁; s₂; s₃)` for
the strategy `⟨s₁, s₂, s₃⟩`. In `game R S T P p q` player 1 sees the partner's choice with
probability `p` and player 2 with probability `q`. Let `p, q ≥ 0`, `p + q ≤ 1` and `p ≤ q`, and
let the payoffs satisfy `S > T ≥ R` and `S > P`. Then both players playing `(0; 0; 1)` is not a
Nash equilibrium (`StrategicGame.IsNash`): player 1 gains by insisting blindly.

This is our derivation from the source's equation (1), not a statement of the source:
Proposition 4 of Unakafov et al. (2020) leaves this pair out of its lists of equilibria without
saying that it is none.
