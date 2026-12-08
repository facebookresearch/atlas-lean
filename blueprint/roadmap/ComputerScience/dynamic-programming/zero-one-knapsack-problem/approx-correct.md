# Correctness of the knapsack FPTAS

For every accuracy $0 < \varepsilon$, every list of
items and every capacity $W$, the set $S$ returned by `approx` is feasible, its reported value is
its true value $v(S)$, and every feasible set $T$ satisfies $(1 - \varepsilon) v(T) \le v(S)$.
