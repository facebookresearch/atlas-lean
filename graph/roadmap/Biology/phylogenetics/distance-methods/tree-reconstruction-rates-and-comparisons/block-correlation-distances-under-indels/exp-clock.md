# Exp Clock

Exponential clock of rate `r` from a uniform draw `u`, with remaining time `t_rem`: for
`r > 0` the clock is `-(log u)/r`, with `log 0` taken as `0` (so `u = 0` gives `0`); for
`r ≤ 0` it is `t_rem + 1`, beyond the remaining time, so the event never fires.
