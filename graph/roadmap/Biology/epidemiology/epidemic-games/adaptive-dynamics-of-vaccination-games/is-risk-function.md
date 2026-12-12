# Infection-risk function of the vaccination game

`IsRiskFunction π pstar` holds when `π` is
non-increasing on `[0, 1]`, `π 0 = 1`, `π p = 0` for every `p ∈ [pstar, 1]`, and `pstar ≤ 1`;
`pstar` stands for the herd-immunity threshold `p*`, and the definition does not ask that `π > 0`
on `[0, pstar)`. Smoothness of `π` is not part of the definition.

## Sources

- N. A. Balabanova and M. H. Duong, *Adaptive dynamics for individual payoff game-theoretic models of vaccination*, arXiv:2411.09519v3 (2024), Section 3, assumptions 3–5 on `π`, with `π(p) = 0` also at `p = p*`, and `p* ≤ 1`, which the source allows ("can be raised to 1"); assumption 1 (`π` smooth) is left to the results that use it, and assumption 2 (`0 < π(p) < 1` on `[0, 1]`) is not assumed.
