# Length Transition

TKF91 length at time `t`, conditional on root length `M`. For
`0 < lam < μ` and `t ≥ 0`, sum the independent descendants of the `M` mortal
links and an independent geometric count for the immortal link: the number of failures before
the first success, with success probability `1 - lam * tkfBeta lam μ t`. This is
birth–death with immigration: rates `lam * (M + 1)` and `μ * M` from state `M`.
Substitutions and alphabet states do not affect this length law.
