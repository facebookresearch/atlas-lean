# Fixation weight of strategy `A` in the frequency-dependent Wright–Fisher game

For a
state `i ∈ {0, …, N}`, `MathlibExt.Probability.BinomialChain.fixationProb N ξ i` with the parameters
`ξ j = ξ_N(j)` (`xi`): the limit as `n → ∞` of the `n`-step transition weights `Pⁿ(i, N)` from `i`
to `N` of the binomial chain `P = MathlibExt.Probability.BinomialChain.matrix N ξ`, defined for
all real inputs and unspecified where the limit does not exist.

## Sources

- T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, J. Math. Biol. 76 (2018), 1–35, Section 2, Eq. (3) (the fixation probability `p_N(i)`).
