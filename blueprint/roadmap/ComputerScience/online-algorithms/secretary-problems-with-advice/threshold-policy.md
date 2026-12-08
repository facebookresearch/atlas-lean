# Threshold hiring rule

With threshold `t` (1-based), hire the first candidate at
position `≥ t` that is best so far (largest rank among all arrivals through the current one),
or hire nobody if there is none. The rule is deterministic: it ignores the random seed.
