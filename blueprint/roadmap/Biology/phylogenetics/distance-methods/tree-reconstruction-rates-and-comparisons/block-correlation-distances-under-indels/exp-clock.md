# Exp Clock

Exponential clock of rate `r` from a uniform draw `u`, with remaining time
`t_rem`. At nonpositive rates the clock exceeds the horizon, so the event
never fires. Endpoint draws are totalized through `Real.log`.
