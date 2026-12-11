# Evolutionary stability at rare errors under public and private indirect reciprocity

For
the benefit `b` and cost `c` of cooperation, the frequency `p` of public interactions, the
observation probability `q` of private ones, the social norm `n` and the action rule `a`,
`IsESSUnderRareErrors b c p q n a` holds when there is `ε > 0` such that, for all error rates
`e` with `0 < e s < ε` in both situations, `a` is evolutionarily stable
(`EvolutionaryGame.IsEvolutionarilyStable`, Maynard Smith and Price) in the symmetric game whose
payoff of `t` against `a` is `mutantPayoff b c p q e n t a`.

## Sources

- H. Ohtsuki, Y. Iwasa and M. A. Nowak, PLoS Comput. Biol. 11 (2015), e1004527, S1 Text, Section 2.3 (an action rule is an ESS when it is its own best response, the case of several best responses left aside) and Section 4.1, Table G (the reduced model: error rates negligibly small but positive). Here stability is Maynard Smith and Price's, in the game of a rare mutant's payoffs, asked for at every error rate below some `ε > 0`.
