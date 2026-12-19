# The value of a Krivine closure is closed

For every Krivine closure $(t,e)$, its value $t[e]$ has no free variables. The term $t$ itself need not be closed. Decoding replaces each free occurrence of a variable in $t$ with the value of a closure found in the environment $e$, or with a fixed dummy constant if the lookup fails (see [Closure](../closure.md) and [Decode](../decode.md)).

Let an occurrence of $\langle\nu,i\rangle$ in $t$ have nesting depth $k$, the number of blocks $\lambda_n$ of $t$ above it. It is bound if $k>\nu$ and free if $k\le\nu$. A free occurrence is looked up at environment depth $\nu-k$, that is, after following $\nu-k$ parent links from $e$, in the same slot $i$; if that frame or that slot is missing, it becomes the dummy constant. A bound occurrence is left unchanged, even if its slot $i$ lies outside the block that binds it, so such a slot does not make the variable free. Constants do not count as variables (see [Closed](../closed.md) and [Scoped](../scoped.md)).

## Sources

- J.-L. Krivine, [*A call-by-name lambda-calculus machine*](https://www.irif.fr/~krivine/articles/lazymach.pdf), author copy dated 4 October 2006, §2, p. 5, the depth of an occurrence and free, bound and dummy occurrences; p. 7, the definition of a closure’s value and the remark following it. The result for raw terms that allow adjacent abstraction blocks is proved here.
- Published version: *Higher-Order and Symbolic Computation* 20(3) (2007), [199–207](https://doi.org/10.1007/s10990-007-9018-9) (not read; unverified).
