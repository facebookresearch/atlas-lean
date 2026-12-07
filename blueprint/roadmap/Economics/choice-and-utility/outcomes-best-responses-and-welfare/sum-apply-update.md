# One-coordinate change of an additive aggregate

Changing coordinate `i` of `σ` to `t`
changes `∑ j, g j (σ j)` by exactly `g i t - g i (σ i)`; the other terms are unchanged. This uses
`Finset.sum_update_of_mem`. The aggregate is a chosen sum of coordinate terms; no payoff of a game
is assumed separable.
