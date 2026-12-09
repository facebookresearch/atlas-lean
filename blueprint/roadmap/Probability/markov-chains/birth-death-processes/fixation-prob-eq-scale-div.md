# Closed form of the fixation probability of a birth–death chain

Let `N ≠ 0`, let
`0 ≤ a i`, `0 ≤ b i` and `a i + b i ≤ 1` for `i ≤ N`, `a 0 = b 0 = a N = b N = 0`, and
`a m > 0`, `b m > 0` at every interior state `0 < m < N`. Then
`BirthDeathChain.fixationProb a b N i = S i / S N` for every `i ≤ N`, where `S` is the scale
function `BirthDeathChain.scale a b`: `S i = 1 + ∑_{j=1}^{i-1} ∏_{k=1}^{j} b k / a k` for
`i ≥ 1`, and `S 0 = 0`.

## Sources

- E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552), (4), with the birth to death ratios `r k = a k / b k`; derived here from `BirthDeathChain.tendsto_fixationProb` and `BirthDeathChain.tendsto_pow_apply_last`.
