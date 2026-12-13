# Srpt Prefix

Prefix schedules for SRPT: `srptPrefix jobs t` agrees with the SRPT
schedule on all slots `s < t` and is idle (`none`) elsewhere.

`srptPrefix jobs 0` is everywhere idle; `srptPrefix jobs (t + 1)` extends the
`t`-prefix with the greedy `srptChoice` at slot `t`. Remaining times at slot
`t` are computed from the `t`-prefix, i.e. from service on slots `s < t`.
