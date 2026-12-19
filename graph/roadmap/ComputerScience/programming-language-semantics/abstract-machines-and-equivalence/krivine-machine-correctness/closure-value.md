# The value of a Krivine closure is closed

For every Krivine closure $(t,e)$, its value $t[e]$ has no free variables. The term $t$ itself need not be closed. Decoding replaces each free variable of $t$ with the value of the closure found in the environment $e$, or with a fixed dummy constant if the lookup fails (see [Closure](../closure.md) and [Decode](../decode.md)).

Constants do not count as variables. A variable that refers to an enclosing block is bound even if its slot lies outside that block (see [Closed](../closed.md) and [Scoped](../scoped.md)).

## Sources

- J.-L. Krivine, [*A call-by-name lambda-calculus machine*](https://www.irif.fr/~krivine/articles/lazymach.pdf), author copy dated 4 October 2006, §2, p. 7, the definition of a closure’s value and the remark following it. The result for raw terms that allow adjacent abstraction blocks is proved here.
- Published version: *Higher-Order and Symbolic Computation* 20(3) (2007), [199–207](https://doi.org/10.1007/s10990-007-9018-9) (not read; unverified).
