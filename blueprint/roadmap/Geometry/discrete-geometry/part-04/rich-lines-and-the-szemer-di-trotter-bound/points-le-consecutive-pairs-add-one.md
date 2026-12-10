# Points le consecutive Pairs add one

A list of points has at most one more entry than it has consecutive pairs:
`points.length ≤ (points.zip (points.drop 1)).length + 1`.
