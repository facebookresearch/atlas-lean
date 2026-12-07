# Counting strategies and time reversal in memory-one adaptive dynamics

Let `b > c > 0`.
Write `A = longRunPayoff R S T P` for the long-run payoff and `ṗ = adaptiveDynamics R S T P p` for
the adaptive dynamics of memory-one strategies `p = (p_CC, p_CD, p_DC, p_DD)` (`p 0, …, p 3`), and
call the donation game the game `(R, S, T, P) = (b - c, -c, b, 0)`. A solution on a set `I ⊆ ℝ` of
times is a curve `p` with `p(t) ∈ (0, 1)⁴` (`IsInterior`), where the dynamics is defined, and
derivative `ṗ(t)` at every `t ∈ I`. Let `𝒞 = {p ∈ [0, 1]⁴ | p_CD = p_DC}` (`countingSet`),
`d = p_CD - p_DC`, `r(p)` the polynomial of the source's Eq. (16) (`denominatorFactor`),
`D(p) = (1 - p_CD + p_DC) r(p)²` (`commonDenominator`), `F` the polynomial vector field
`fᵢ (b gᵢ + c hᵢ)` of the source's Eqs. (17)–(18) (`rescaledField b c`), and
`p̃ = (1 - p_DD, 1 - p_DC, 1 - p_CD, 1 - p_CC)` (`dualStrategy`).

1. *Counting strategies are invariant.* For all payoffs `R, S, T, P` and every solution on a
   preconnected set `I` (an interval) containing `0`, if `p(0) ∈ 𝒞` then `p(t) ∈ 𝒞` for all
   `t ∈ I`.
2. *The equation for `d`* in the donation game: for `p ∈ (0, 1)⁴`, the common denominator `D(p)`
   of the dynamics is positive and `D(p) ṗ = F(p)`; `Φ(p) = -p_DD (1 - p_DD + p_CC) (1 - p_CC) /
   D(p)` is negative, and `ḋ = Φ(p) (b - c) (1 - p_CD + p_DC) d (p_CC - p_CD - p_DC + p_DD)`.
3. *Off `𝒞`, `|d|` decreases exactly where `p_CC + p_DD > p_CD + p_DC`.* Along every solution of
   the donation game, at every time `t` with `d(t) ≠ 0`, `|d|` has a derivative `r` at `t`, and
   `r < 0` exactly when `p_CC + p_DD > p_CD + p_DC`.
4. *`𝒞` is not a local attractor* of the donation game: no neighbourhood `U` of `𝒞` is such that
   every solution on `[0, ∞)` with `p(0) ∈ U` approaches `𝒞`, its distance to `𝒞` tending to `0`
   as `t → ∞`.
5. *Memory-n strategies.* For all `n`, all payoffs and every sequence `s` of `n` moves, every
   solution `p` of the memory-`(n + 1)` adaptive dynamics (`MemoryNAdaptiveDynamics`) on a
   preconnected set `I`, with all coordinates in `(0, 1)`, that has
   `p_(C s; D s) = p_(D s; C s)` (`historyCD s`, `historyDC s`: in the oldest remembered round
   the player cooperated and the co-player defected, respectively the reverse, and in each later
   round both players made the move `sᵢ`) at one time of `I` has it at every time of `I`.
6. *Time reversal* in the donation game: if `p` is a solution on `(a', b')`, then `t ↦ p̃(-t)` is
   a solution on `(-b', -a')`.
7. *The involution.* For `p ∈ [0, 1]⁴`, `p̃ ∈ [0, 1]⁴` and the dual of `p̃` is `p`, and `p̃` is the
   reflection of `p` through the plane `p_CC + p_DD = 1, p_CD + p_DC = 1`: the midpoint
   `(p + p̃) / 2` lies on the plane and `p - p̃` is orthogonal to every vector `v` with
   `v_CC + v_DD = 0` and `v_CD + v_DC = 0`.
8. *Critical points.* If `p ∈ (0, 1)⁴` is a critical point of the donation game, `ṗ = 0`, then so
   is `p̃`.
9. *Limit sets.* For every solution `p` of the donation game on all of `ℝ`, `p ↦ p̃` maps the
   forward limit set of `p`, its cluster points as `t → ∞`, onto the backward limit set of
   `t ↦ p̃(-t)`, its cluster points as `t → -∞`, and the backward limit set of `p` onto the
   forward limit set of `t ↦ p̃(-t)`.

## Sources

- P. LaPorte, C. Hilbe and M. A. Nowak, "Adaptive dynamics of memory-one strategies in the repeated donation game", PLoS Comput. Biol. 19 (2023), e1010987: Results, "Structural properties of adaptive dynamics", and in Methods, Propositions 1 and 6 (item 1); Eqs. (15)–(21), the positivity of the common denominator stated before Eq. (17) (item 2; the printed `g₄` of Eq. (18) should read `g₁(1 - w, 1 - z, 1 - y, 1 - x)`, the form used here); the paragraph after the proof of Proposition 1, whose sentence on the decrease of `d` holds off `𝒞` (items 3 and 4); Proposition 7, Eq. (42) and the notation before Proposition 7 (item 5); Results, "Structural properties of adaptive dynamics", before Eq. (7) (item 6), and Proposition 2 and Eq. (22) with the paragraph after it (items 6–9).
