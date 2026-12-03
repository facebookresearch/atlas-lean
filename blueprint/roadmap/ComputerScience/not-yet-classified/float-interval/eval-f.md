# Eval F

Stepwise outward-rounded evaluation of an interval expression.
Variable intervals pass through after the `floatOk` check on both endpoints
plus the order check, and negation is exact (no rounding at `var`/`neg` nodes);
division nodes fail unconditionally. A `const`, `add`, `sub` or `mul` node fails
the whole evaluation when a constant, or an unrounded operation bound computed
from its already-rounded children, lies outside `[-M, M]` with
`M = maxFloat p qmax`.
