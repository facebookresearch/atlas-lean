# Raw defined on model Events

When both runs succeed, `t` is reachable from `s` and the project is covered, both raw outputs
are defined on every model event. Coverage alone does not suffice: it holds vacuously when there
are no activities, and then `earliestStart` is undefined at the model event `t` when `s ≠ t`.
(`C9`)
