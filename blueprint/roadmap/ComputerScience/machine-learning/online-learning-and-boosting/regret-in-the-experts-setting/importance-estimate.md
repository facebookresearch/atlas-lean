# Importance Estimate

The **importance-weighted estimate** of arm `j` when arm `a` was drawn with probability `p a`
and its reward `x a` observed: `x a / p a` if `a = j`, and `0` otherwise. At a draw of probability
`0` the value is the zero extension `x a / 0 = 0`; it never enters a mean, where it is multiplied
by `p a = 0`.
