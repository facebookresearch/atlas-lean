# At the endpoint `p₁₂ = 0`, `p₂₁ = 1`, Nash equilibria depend only on the reached entries

For all real `R`, `S`, `T`, `P`, in `game R S T P 0 1`, where player 1 never sees the partner's
choice and player 2 always does: two strategy pairs `σ` and `τ` that differ only in player 1's
second and third entries and in player 2's first entry are Nash equilibria
(`StrategicGame.IsNash`) together. There condition (6), `p₁₂ (S - R) ≤ (1 - p₂₁) (T - R)`,
holds with equality.

This is our derivation from the source's equation (1), not a statement of the source, which
assumes both visibilities strictly between `0` and `1`.
