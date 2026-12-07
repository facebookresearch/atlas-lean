# Round outcome distribution of the iterated prisoner's dilemma

When player I uses `σ` and
player II uses `τ`, `outcomeDist σ τ t o` is the sum, over the histories `h` of the first `t`
rounds, of the weight of `h` times the weight of outcome `o` in round `t` after `h`. In each round
both players act independently: player I cooperates with probability `σ.coop t h` and player II
with probability `τ.coop t h'`, where `h'` is `h` with `CD` and `DC` exchanged; the weight of a
history is the product of the weights of its outcomes. Outcomes are seen from player I's side.

## Sources

- C. Hilbe, A. Traulsen and K. Sigmund, Games and Economic Behavior 92 (2015), 41–52, Eq. (3).
