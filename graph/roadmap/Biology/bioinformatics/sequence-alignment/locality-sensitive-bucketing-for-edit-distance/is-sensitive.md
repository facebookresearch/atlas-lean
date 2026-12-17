# Is Sensitive

A bucketing of fixed-length words is `(near, far)`-sensitive if `near < far`, every pair at
unit-cost Levenshtein distance at most `near` shares a label, and every pair at distance at least
`far` has disjoint label sets.
