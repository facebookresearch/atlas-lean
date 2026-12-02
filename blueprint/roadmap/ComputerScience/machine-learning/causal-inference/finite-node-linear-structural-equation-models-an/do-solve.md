# Surgery $\operatorname{do}(X_k = a)$

**Surgery `do(X_k = a)`** on a linear SEM: the `k`-th structural equation is replaced by
`X_k = a`, i.e. row `k` of `B` is replaced by zero and the `k`-th noise term by the constant
`a`; the other equations and noise terms are unchanged. With $B'$ the matrix $B$ with row $k$
set to $0$ and $e'$ the noise vector $e$ with $e_k$ replaced by $a$, the result is
$(1 - B')^{-1} e'$, for any $B$ (with the matrix inverse taken as $0$ when $1 - B'$ is
singular, as for the [solution of linear structural equations](solve.md)).

When $B$ is strictly lower triangular, this vector is the unique solution of the modified
system ([Surgery replaces the $k$-th structural equation by $X_k = a$](eq-do-solve-iff.md)).
