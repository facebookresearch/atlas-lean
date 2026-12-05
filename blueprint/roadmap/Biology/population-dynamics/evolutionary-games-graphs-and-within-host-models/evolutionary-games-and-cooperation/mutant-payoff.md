# Payoff of a rare mutant under public and private indirect reciprocity

For the benefit
`b` and cost `c` of cooperation, the frequency `p` of public interactions, the observation
probability `q` of private ones, the error rates `e`, the social norm `n`, the mutant action rule
`t` and the resident action rule `a`, let `g = goodFraction p q e n a`, `q̄ = p + (1 - p) q` and
`h = I / q̄`, where `I = p · R inPublic + (1 - p) q · R inPrivate`,
`R s = g · ρ s (n s G (t s G)) + (1 - g) · ρ s (n s B (t s B))`, `ρ s` is `1 - e s` at the
reputation `G` and `e s` at `B`, and `x / 0 = 0`. Write `χ x` for `1` at `x = C` and `0` at `D`,
and `K r f s = r · χ (f s G) + (1 - r) · χ (f s B)`. Then `mutantPayoff b c p q e n t a` is
`(-c · (p · K g t inPublic + (1 - p) · K g t inPrivate) +
b · (p · K h a inPublic + (1 - p) · K h a inPrivate)) / 2`. When `0 < p < 1`, `0 ≤ q ≤ 1` and
each `e s` lies in `(0, 1)`, it is read as the payoff per interaction of a rare player following
`t` among residents following `a`: as donor it meets recipients good with probability `g`, and as
recipient it is good with probability `h`.

## Sources

- H. Ohtsuki, Y. Iwasa and M. A. Nowak, PLoS Comput. Biol. 11 (2015), e1004527, S1 Text, Section 5.1, eqs. (5.5)–(5.7) (the payoff per interaction, a player acting as donor or as recipient with probability `1/2` each), for a rare mutant, with the continuation probability `ω` set to `1` (derived here; the source's reduced model takes `ω → 1`, Section 4.1).
