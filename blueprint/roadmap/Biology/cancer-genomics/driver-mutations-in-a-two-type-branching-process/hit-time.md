# First time with `n` cells

`σₙ = inf {t ≥ 0 : Z(t) = n}`, where `Z(t) = popSize 1 1 0 t ω`
is the number of cells alive at time `t` in `BirthDeathTumourTree` with one founder, division
rate `1` and death rate `0`; when no such time exists the value is `sInf ∅ = 0`.

## Sources

- D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*, arXiv:1905.12355v3 (2020), Section 3.3.
