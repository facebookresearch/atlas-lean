# Computing a term by a prefix invariant

Let $P$ be a property of finite arrays of
integer terms, $a$ the list of initial conditions, $j\ge 0$ the target index, and $v$ an optional
integer. Fix either padding choice. Suppose $P$ holds for $a$, and whenever $P$ holds for an
array $x$ of size $m\lt j$, the next term is defined and appending it preserves $P$. If the lookup
at $j$ equals $v$ in every array of size at least $j$ that satisfies $P$, then the term at $j$
equals $v$.
