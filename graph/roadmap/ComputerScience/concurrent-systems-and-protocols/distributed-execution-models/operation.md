# Operation

A transition operation over actions `A`, channels `C` and messages `M`: `send c m` sends the
message `m` on channel `c`, `receive c m` receives `m` from channel `c`, and `action a` performs
the visible action `a` when `a = some a'` or the internal action `τ` when `a = none`.
