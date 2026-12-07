# Hedge weight after one more round

In a finite game with nonempty action sets, costs in
`[-M, M]` and positive learning rates, the round `t + 1` weight of a pure action is its round `t`
weight times the exponential of minus its player's rate times the action's expected cost
against the round `t` mix of the opponents.
