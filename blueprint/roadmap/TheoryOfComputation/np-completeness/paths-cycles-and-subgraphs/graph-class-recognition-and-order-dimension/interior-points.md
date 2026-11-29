# Interior points of a bend path

For a triple `P = (a, c, b)` of points of `ℕ × ℕ`, with `double` doubling both coordinates:
the points of `ℕ × ℕ` lying between `double a` and `double c` in both coordinates, or between
`double c` and `double b` in both coordinates, other than `double a` and `double b`. When `P` is
a one-bend path (`IsOneBendPath`: the leg `a`-`c` horizontal and the leg `c`-`b` vertical, or the
other way round, and `a ≠ b`), these are its interior points on the grid refined by a factor of
`2`: the refined grid points of the doubled path other than its doubled endpoints. For a leg that
is neither horizontal nor vertical, the points between its doubled ends form a box, not a leg.
