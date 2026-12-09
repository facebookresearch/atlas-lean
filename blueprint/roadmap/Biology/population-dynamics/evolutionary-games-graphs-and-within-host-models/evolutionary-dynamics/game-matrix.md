# Step matrix of the two-strategy Moran game

The matrix
`MathlibExt.Probability.BirthDeathChain.prob` of the birth–death chain on the states
`{0, 1, …, N}` whose up- and down-step weights are `α` (`up`) and `β` (`down`): its entry at
`(i, j)` is `α i` for `j = i + 1`, `β i` for `j + 1 = i`, `1 - α i - β i` for `j = i` and `0`
otherwise. The definition accepts any real parameters.

## Sources

- E. P. Souza, E. M. Ferreira and A. G. M. Neves, "Fixation probabilities for the Moran process in evolutionary games with two strategies: graph shapes and large population asymptotics", arXiv:1805.00117 (2018), Section 2, Eqs. (4), (5) and the unnumbered `P_{i → i} = 1 - α_i - β_i` between them.
