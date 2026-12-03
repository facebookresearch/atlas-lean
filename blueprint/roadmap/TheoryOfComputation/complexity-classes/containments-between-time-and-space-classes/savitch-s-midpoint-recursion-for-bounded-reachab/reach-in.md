# Savitch midpoint predicate

Bounded reachability by midpoint recursion, for a decidable relation $R$ on a finite type $C$ with decidable equality (tested at level $0$). At
level $0$ the predicate accepts $(x, y)$ when $x = y$ or $R(x, y)$. At level $k + 1$ it accepts
$(x, y)$ when some midpoint $z$ is accepted at level $k$ both from $x$ and toward $y$, the midpoint
being found by exhaustive search over the finite type.

## Remarks

Not stated by this definition: the predicate at level $k$ holds exactly when $y$ is reachable from
$x$ in at most $2^k$ steps, which [its own page](reach-in-iff-relates-within-steps.md) states.
