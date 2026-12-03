# Dp Problem

Rod cutting as a dynamic-programming problem over rod lengths:
subproblem `j` depends on every shorter length, the step maximizes
price-plus-remainder over the first cut, and the cost of `j` is the
number of first-cut candidates.
