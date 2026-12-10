# Surgery replaces the $k$-th structural equation by $X_k = a$

For a recursive (strictly
lower triangular) `B`, `doSolve B k a e`, the surgery `do(X_k = a)`, is the unique vector that
equals `a` at `k` and satisfies the original structural equation `X_i = (B X)_i + e_i` at every
other node.
