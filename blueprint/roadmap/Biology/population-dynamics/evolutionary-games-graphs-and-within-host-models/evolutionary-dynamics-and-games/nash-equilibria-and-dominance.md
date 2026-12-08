# Equilibria of the transparent anti-coordination game among the strategies (x; 0; 1)

Write `(s₁; s₂; s₃)` for the strategy `⟨s₁, s₂, s₃⟩` and `E_{a,b}` for
`expectedPayoff R S T P a b`, the source's equation (1), which is defined for all real `a` and
`b` and is the expected payoff of a player who sees the partner's choice with probability `a`
while the partner sees the player's with probability `b` when `a, b ≥ 0` and `a + b ≤ 1`. In
`game R S T P p₁₂ p₂₁` player 1 sees the partner's choice with
probability `p₁₂` and earns `E_{p₁₂,p₂₁}`, and player 2 sees it with probability `p₂₁` and earns
`E_{p₂₁,p₁₂}`. Let the payoffs satisfy `S > T > R` and `S > P`; this includes the
anti-coordination game, `S > T > R > P` with `A₁` insisting and `A₂` accommodating, the
Hawk–Dove game, `S > P > T > R`, and the Leader game, `S > T > P > R`.

* *Dominance*: for every `a ≥ 0` and every real `b`, against every partner strategy the
  strategies `(s₁; 0; s₃)` and `(s₁; s₂; 1)` earn under `E_{a,b}` at least as much as
  `(s₁; s₂; s₃)`, and each of them dominates `(s₁; s₂; s₃)` for `E_{a,b}`
  (`EvolutionaryGame.Dominates`).
* *Equilibria*: let `p₁₂, p₂₁ ≥ 0`, `p₁₂ + p₂₁ ≤ 1` and `p₁₂ ≤ p₂₁`. Among the strategy pairs
  in which each player plays `(0; 0; 1)` or `(1; 0; 1)`, the Nash equilibria
  (`StrategicGame.IsNash`) are: player 1 playing `(0; 0; 1)` and player 2 playing `(1; 0; 1)`,
  if and only if `p₂₁ / (1 - p₁₂) ≤ (T - R) / (S - R)` (condition (5)); player 1 playing
  `(1; 0; 1)` and player 2 playing `(0; 0; 1)`, if and only if
  `p₁₂ (S - R) ≤ (1 - p₂₁) (T - R)` (condition (6)); and both playing `(1; 0; 1)`, if and only
  if `p₁₂ (S - R) ≥ (1 - p₂₁) (T - R)`. Both playing `(0; 0; 1)` is no Nash equilibrium. When
  `p₁₂ (S - R) = (1 - p₂₁) (T - R)`, player 2 earns `T` against `(1; 0; 1)` with every
  `(x; 0; 1)`. Moreover `p₁₂ ≤ 1 / 2` and `1 - p₁₂ > 0`, and condition (5) implies condition
  (6). When condition (5) holds, there are `x, y ∈ [0, 1]` with
  `x = ((1 - p₂₁) (S - P) - p₁₂ (T - P)) / ((1 - p₁₂ - p₂₁) (T + S - P - R))` and
  `y = ((1 - p₁₂) (S - P) - p₂₁ (T - P)) / ((1 - p₁₂ - p₂₁) (T + S - P - R))` such that player
  1 playing `(x; 0; 1)` and player 2 playing `(y; 0; 1)` is a Nash equilibrium; when (5) holds
  strictly, `p₂₁ / (1 - p₁₂) < (T - R) / (S - R)`, this equilibrium is mixed: `0 < x < 1` and
  `0 < y < 1`.
* *Endpoint*: at `p₁₂ = 0` and `p₂₁ = 1`, `1 - p₂₁ = 0` and condition (6) holds with equality.
  Two strategy pairs that differ only in player 1's second and third entries and in player 2's
  first entry give each player the same expected payoff for all real payoffs `R`, `S`, `T`,
  `P`, that is, the same play, and one of them is a Nash equilibrium if and only if the other is.
* *Example*: for `(S, T, R, P) = (4, 3, 2, 1)` and `p₁₂ = p₂₁ = p`, among the strategy pairs
  in which player 1 plays `(x; 0; 1)` and player 2 plays `(y; 0; 1)` with `x, y ∈ [0, 1]`: if
  `0 ≤ p < 1 / 3`, the Nash equilibria are those with `x = 1` and `y = 0`, with `x = 0` and
  `y = 1`, and with `x = y = (3 - 5p) / (4 - 8p)`, a number strictly between `0` and `1`; if
  `1 / 3 < p ≤ 1 / 2`, the only one is that with `x = y = 1`.

The game also has Nash equilibria in other strategies, such as `((1; 0; 0), (1; 0; 0))` for
`(S, T, R, P) = (4, 3, 2, 1)` and `p₁₂ = p₂₁ = 1 / 4`; the lists above are those among the
strategies `(x; 0; 1)`, each of which earns at least as much as every strategy with first entry
`x`, by the dominance above.

## Sources

- A. M. Unakafov, T. Schultze, A. Gail, S. Moeller, I. Kagan, S. Eule and F. Wolf, "Emergence and suppression of cooperation by action visibility in transparent games", PLoS Comput. Biol. 16(1) (2020) e1007588, Methods: Lemma 5 (the dominance), Lemma 6 and Proposition 4 (the equilibria and equation (7), for visibilities strictly between `0` and `1`, with both players playing `(1; 0; 1)` when condition (6) fails), Remark 1 (condition (5) implies (6)), Corollary 7 (the example, for `p < 1 / 3` and `p > 1 / 3`; it also claims that both insisting blindly is the only equilibrium at `p = 1 / 3`, where `((0; 0; 1), (1; 0; 1))` is one too) and Proposition 8 (the payoffs `S > T > R`, `S > P`). The case of equality in condition (6) and the endpoint follow from the source's equation (1).
