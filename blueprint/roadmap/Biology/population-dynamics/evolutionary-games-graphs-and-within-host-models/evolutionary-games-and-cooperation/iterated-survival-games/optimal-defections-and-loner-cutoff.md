# Optimal end-game defections and the loner cutoff

In the iterated survival game,
assume `c > a > d > b`, `a > (b+c)/2`, and the source's strictly interior survival
probabilities. The normalized gain has the stated two-exponential form away from
`q = a², bc`, and at most one critical point on `[0, ∞)`. One final defection is always advantageous
in a nonempty game. The cutoff is strictly between `a²` and `a`.

Below the cutoff, an integer optimum `J q` works for every game length, truncated to
that length. It is nondecreasing in loner survival, tends to one as loner survival
approaches zero from above, and diverges as it approaches the cutoff from below.
A positive real maximizer exists even at `q = a²` and `q = bc`; away also from `q = c`,
it is the logarithmic switch point. The integer optimum is its floor or ceiling;
if the game ends before this point, full defection is optimal. At or above the cutoff,
the payoff strictly increases over feasible indices and full defection is optimal.
Integer ties are allowed; limits refer to the horizon-independent optimum, not a
fixed finite game. `hb`, `hc`, and the strict payoff ordering put the four paired
survival probabilities in `(0,1)`; each quantified loner probability is also in `(0,1)`.

It is stronger than the planned page "Optimal number of end-game defections and the loner
cutoff": it also asserts that the gain is differentiable and has at most one critical point on
`[0, ∞)`, where the page and the source say only that its slope changes sign at most once.

## Sources

- O. Salagnac and J. Wakeley, "The consequences of switching strategies in a two-player iterated survival game", Journal of Mathematical Biology 82 (2021), Article 17, Sect. 3, Eqs. (15)–(26) and Appendix 1, https://doi.org/10.1007/s00285-021-01569-3. The payoff is the one in `Domains.Biology.Ecology.IteratedSurvivalGame.survivalProb_closed_form`.
