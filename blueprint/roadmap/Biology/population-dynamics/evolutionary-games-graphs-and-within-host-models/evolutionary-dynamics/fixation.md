# Normalized scale function of the two-strategy Moran game

`π i = S i / S N`, where `S` is
the scale function `MathlibExt.Probability.BirthDeathChain.scale` of the chain with up- and
down-step weights `α` (`up`) and `β` (`down`), that is, `S i = ∑_{k < i} ∏_{m=1}^{k} β m / α m`.
The definition accepts any real parameters, with `x / 0` read as `0`; the model's states are
`0 ≤ i ≤ N`.

## Sources

- E. P. Souza, E. M. Ferreira and A. G. M. Neves, "Fixation probabilities for the Moran process in evolutionary games with two strategies: graph shapes and large population asymptotics", arXiv:1805.00117 (2018), Section 2, Eqs. (11) and (12).
