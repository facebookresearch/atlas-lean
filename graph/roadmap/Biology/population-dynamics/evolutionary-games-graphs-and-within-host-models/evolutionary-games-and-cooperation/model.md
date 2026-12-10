# Event-based focal-game model with background events and density-dependent recruitment

(Argasinski and Broom 2018). Individuals of the strategies `i : ι` play a focal game at rate
`τ_F` (`focalRate`) and take part in background events at rate `τ_B` (`backgroundRate`). A
background event yields on average `W_B` newborns (`backgroundFertility`) and kills its
participant with probability `d_B` (`backgroundDeath`). In a focal game against an opponent of
strategy `j`, a strategy-`i` individual survives with probability `s_i(e_j)` and a survivor
produces `W_i(e_j)` newborns (`fertility i j`), where `e_j` is the frequency vector with all
weight on `j`; `s_i(q)` (`survival q i`) is the survival payoff of strategy `i` at the strategy
frequencies `q`. Newborns are recruited with the juvenile survival `1 - n / K`, where `n` is the
population size and `K` (`capacity`) the carrying capacity (with `x / 0 = 0`, the juvenile
survival is `1` when `K = 0`).

These readings are the model's: the fields are arbitrary real numbers, `survival` an arbitrary
function and `fertility` an arbitrary matrix, and each result states the conditions it needs.

## Sources

- K. Argasinski and M. Broom, Theory Biosci. 137 (2018) 33–50, The general model, Eqs (1)–(3).
