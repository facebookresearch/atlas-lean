# Social norm stabilizing an action rule under indirect reciprocity

For the parameters `b`,
`c`, `α`, `β` and `μ` of `invasionPayoff`, the social norm `n` stabilizes the action rule `s` when
`1 - μ ≤ g · χ (s G) + (1 - g) · χ (s B)`, where `g = equilibriumGood μ n s` and `χ x` is `1` for
`x = C` and `0` otherwise, and `s` is evolutionarily stable
(`EvolutionaryGame.IsEvolutionarilyStable`) in the symmetric game whose payoff of `t` against `s`
is `invasionPayoff b c α β μ n t s`.

## Sources

- H. Ohtsuki, Y. Iwasa and M. A. Nowak, Nature 457 (2009), 79–82, Supplementary Information, Section 2, criteria CO and ES; CO there asks for more than a fraction `1 - μ` of cooperative interactions, which the source's own solutions attain with equality.
