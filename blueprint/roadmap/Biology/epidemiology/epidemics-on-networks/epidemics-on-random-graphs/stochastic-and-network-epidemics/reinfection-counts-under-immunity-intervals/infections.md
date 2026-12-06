# Number of infections in the discrete hardcore Poisson model

For an exposure pattern
`ω : Fin N → Bool` of the days `1, …, N`, where day `i + 1` brings an exposure when `ω i` is
`true`, `infections L ω` is the number of days on which an exposure is an infection: an exposure
on day `x` is an infection unless an infection on some day `y < x` has `x ≤ y + L`. So an infection
on day `x` makes the individual immune on days `x + 1, …, x + L`, and exposures on those days are
ignored.

## Sources

- I. Cherednik, *Discrete Poisson hardcore 1D model and applications*, Contemporary Mathematics 823 (2025), 169–187; arXiv:2202.09176 (v3), Section 2, "Adding immunity".
