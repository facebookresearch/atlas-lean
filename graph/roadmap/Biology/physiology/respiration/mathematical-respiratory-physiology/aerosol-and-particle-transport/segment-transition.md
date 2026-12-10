# Segment Transition

The transition row of segment `k`: to the captured state with probability
`1 - escapeProbability k`; for a terminal segment, to the escaped state with probability
`escapeProbability k`; for a segment with daughters `a`, `b`, to `segmentState a` with
probability `escapeProbability k * flow a` and to `segmentState b` with probability
`escapeProbability k * flow b`; every other entry is zero.
