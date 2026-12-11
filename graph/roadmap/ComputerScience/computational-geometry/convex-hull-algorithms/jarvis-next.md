# One wrapping step of Jarvis's march

Given the previous point `prev` (`none` when there
is no previous point) and the current point `curr`, discard `curr` and, when present, `prev`
from the input. If no candidates remain, return `curr`. Otherwise start with the first
candidate and replace the current best `b` by each challenger `r` for which
`direction curr r b < 0`, charging one orientation test per challenger. The cost model charges
one unit per orientation test.
