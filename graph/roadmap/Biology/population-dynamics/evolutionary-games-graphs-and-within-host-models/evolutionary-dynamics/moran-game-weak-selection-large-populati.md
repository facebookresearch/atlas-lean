# Weak-selection and large-population limits in the two-strategy Moran game

In the Moran
process with `N` individuals of types `A` and `B` and payoff matrix `!![a, b; c, d]`, the fitnesses
with `i` individuals of type `A` are `f_A(i) = (a (i-1) + b (N-i)) / (N-1)` and
`f_B(i) = (c i + d (N-i-1)) / (N-1)` (`MoranGameGraphShapes.fitA` and `fitB` with selection
parameter `1`). Write `ρ_A = fixation N a b c d 1 1` and `ρ_B = 1 - fixation N a b c d 1 (N - 1)`;
for `N ≥ 2` and positive payoffs these are the fixation probabilities of a single `A` and of a
single `B` (`MoranGameGraphShapes.moranGame_fixation_graph_shapes`). Under weak selection each
payoff `x` is replaced by `1 + w x`, giving `ρ_A(N, w)` and `ρ_B(N, w)`. Write `HoldsWN` and
`HoldsNW` for statements true in the wN and in the Nw limit, and `AsympWN f g` and `AsympNW f g`
for `f ∼ g + o(w)` in the wN and in the Nw limit, with `w → 0` through `w > 0`. Then, in the
order of the conjuncts:

1. For all real payoffs, in the wN limit: `ρ_A ∼ 1/N + (w/6)(a + 2b - c - 2d) + o(w)`;
   `ρ_A > 1/N` iff `a + 2b > c + 2d`, or `a + 2b = c + 2d` and `b > c`; and `ρ_A > ρ_B` iff
   `a + b > c + d`, or `a + b = c + d` and `b > c`.
2. For positive payoffs, with `I = ∫_0^1 log ((d + x (c - d)) / (b + x (a - b))) dx`, as
   `N → ∞`: `ρ_A → 0` if `b ≤ d`, or `b > d`, `a < c` and `I > 0`;
   `ρ_A → (b - d)(c - a) / (b (c - a) + c (b - d) √(a c / (b d)))` if `b > d`, `a < c` and `I = 0`;
   and `ρ_A → (b - d) / b` if `b > d` and either `a ≥ c` or `I < 0`.
3. For all real payoffs, in the Nw limit: `ρ_A ∼ (b - d) w + o(w)` if `b > d` and either
   `a + b > c + d`, or `a + b = c + d` and `c > b`; `ρ_A ∼ ((b - d)/2) w + o(w)` if `b > d`,
   `a + b = c + d` and `b = c`; `ρ_A ∼ 0 + o(w)` if `b ≤ d`, or `a + b < c + d`, or
   `a + b = c + d` and `c < b`; `ρ_A > 1/N` iff `b > d` and either `a + b > c + d` or
   `a + b = c + d` with `b ≤ c`, or `b = d` and `a > c`, or `b = d`, `a = c` and `b > c`; and
   `ρ_A > ρ_B` iff `a + b > c + d`, or `a + b = c + d` and either `(c - a)(c - b) > 0` or
   `a = c < b`.

## Sources

- C. Sample and B. Allen, "The limits of weak selection and large population size in evolutionary game theory", arXiv:1610.07081v1 (2016), Definitions 1–4, Theorems 1–4, 6 and 8 and Corollaries 5, 7 and 9. Item 1 is Theorems 1–3 and item 2 is Theorem 4; the source states Theorems 1–3 and Corollaries 5, 7 and 9 for an arbitrary payoff matrix, as items 1 and 3 do. Outside the case `a + b = c + d`, item 3 is Corollaries 5, 7 and 9. In that case the source prints `ρ_A ∼ ((b - d)/2) w + o(w)` whenever `b > d` (Corollary 5), `ρ_A > 1/N` whenever `b > d` (Corollary 7 (i)) and `ρ_A > ρ_B` iff `b > c` (Corollary 9 (ii)); each of these fails for some such payoffs. Their proofs take the integral `I` of the payoffs `1 + w x` to be `0` when `a + b = c + d`; for every `w > 0` at which the payoffs `1 + w x` are positive, it is `0` only when `a = c` or `b = c`, and otherwise has the sign of `(a - c)(c - b)`. Item 3 states the conditions that follow, derived here from Theorems 4, 6 and 8.
