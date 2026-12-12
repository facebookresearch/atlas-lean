# Central daemon lts

On a ring of `m + 1` machines, configurations assign one counter modulo `K` to each machine
(an integer counter when `K = 0`). There is a single transition label. A transition from `x` to
`y` exists exactly when one privileged machine makes its prescribed move in `x` and all other
machines keep their values.
