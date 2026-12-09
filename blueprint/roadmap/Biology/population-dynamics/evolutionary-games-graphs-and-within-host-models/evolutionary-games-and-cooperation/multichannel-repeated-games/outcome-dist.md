# Round outcome distribution of a multichannel game

When player I uses `σ` and player II
uses `τ`, `outcomeDist σ τ t ω` is the sum, over the histories `h` of the first `t` rounds, of the
weight of `h` times the weight of the outcome `ω : Fin m → Fin 4` in round `t` after `h`. In each
round both players act independently: player I plays the profile `a` with probability
`σ.play t h a` and player II the profile `a'` with probability `τ.play t h' a'`, where `h'` is `h`
with `CD` and `DC` exchanged in every game; the weight of a history is the product of the weights
of its outcomes. Outcomes are seen from player I's side.

## Sources

- K. Donahue, O. P. Hauser, M. A. Nowak and C. Hilbe, Nature Communications 11 (2020), 3885, Supplementary Note 5, proof of Akin's lemma, Eq. (51), where `v(t)` is the expected outcome distribution of round `t`.
