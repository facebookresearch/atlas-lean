# Lockdown switching policy

`fpspModulation X Y βp βm t = βm + (βp - βm) * s t`, where
`s = pwmSignal (X + Y) (fun _ => X / (X + Y))`. By the definition of `pwmSignal`, for
`X + Y > 0` the signal `s` is `1` on `[k (X + Y), k (X + Y) + X)` and `0` on
`[k (X + Y) + X, (k + 1) (X + Y))` for every integer `k`: `X` open days at `βp`, then `Y`
lockdown days at `βm`.

## Sources

- Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604, Results, Eq. (3), with period `T = X + Y` and duty cycle `DC = X / T`.
