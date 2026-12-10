# Optimal end-game defections and the loner cutoff

In the iterated survival game,
assume `c > a > d > b`, `a > (b+c)/2`, `0 < b`, `c < 1`, and the source's strictly interior
survival probabilities. Then `bc < a²` (Eq. (18)), and the cutoff is strictly between `a²` and
`a`. For every loner survival probability `q ∈ (0, 1)`: defecting in the last `j` of `n` rounds
changes the survival probability by `A(S_j; S₀) - A(S₀; S₀) = a^(2n) · defectionGain a b c q j`;
for `q ≠ a², bc` and `t ≥ 0`, `defectionGain a b c q t = (q - c)/(q - bc) · (bc/a²)^t +
(c(1 - b)/(q - bc) - a(1 - a)/(q - a²)) · (q/a²)^t - (q - a)/(q - a²)` (Eq. (19)); one final
defection in a game of `n ≥ 1` rounds changes it by `a^(2(n-1)) · (c - a) > 0`; and the gain is
differentiable with at most one critical point on `[0, ∞)`.

Below the cutoff, an integer optimum `J q ≥ 1` works for every game length, truncated to
that length. It is nondecreasing in loner survival, tends to one as loner survival
approaches zero from above, and diverges as it approaches the cutoff from below.
A positive real maximizer exists even at `q = a²` and `q = bc`; away also from `q = c`,
it is the logarithmic switch point. The integer optimum is its floor or ceiling, and in a
game longer than this point every best reply is its floor or ceiling; if the game ends before
this point, full defection is optimal. At or above the cutoff,
the payoff strictly increases over feasible indices and full defection is optimal.
Integer ties are allowed; limits refer to the horizon-independent optimum, not a
fixed finite game. `0 < b`, `c < 1`, and the strict payoff ordering put the four paired
survival probabilities in `(0,1)`; each quantified loner probability is also in `(0,1)`.

It is stronger than the planned page "Optimal number of end-game defections and the loner
cutoff": it also asserts that the gain is differentiable and has at most one critical point on
`[0, ∞)`, where the page and the source say only that its slope changes sign at most once,
and it also covers the case `q = bc`, which the source does not treat.

## Sources

- O. Salagnac and J. Wakeley, "The consequences of switching strategies in a two-player iterated survival game", Journal of Mathematical Biology 82 (2021), Article 17, Sect. 3, Eqs. (15)–(26) and Appendix 1, https://doi.org/10.1007/s00285-021-01569-3. The payoff is the one in `Domains.Biology.Ecology.IteratedSurvivalGame.survivalProb_closed_form`.
