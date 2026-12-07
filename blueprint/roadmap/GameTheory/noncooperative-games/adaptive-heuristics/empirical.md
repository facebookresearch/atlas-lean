# Empirical

Empirical frequency of action `i` over rounds `0, …, t - 1`. For `t ≥ 1` this is a probability
vector (`empirical_sum`); at `t = 0` there is no history and Lean's `x / 0 = 0` makes it the zero
vector, which is not a law.
