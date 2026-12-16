# Correctness of the profit-indexed knapsack algorithm on arrays

Let the weight and value
arrays store the item weights and values, and let $p_k$ be the $k$-th entry of the profit array.
Then the set $S$ returned by `solveCore` is feasible for $W$, its reported value is its true total
value, and every feasible set $T$ has total profit at most that of $S$. The returned set is the
one selected by `walk` at the optimal reachable profit.
