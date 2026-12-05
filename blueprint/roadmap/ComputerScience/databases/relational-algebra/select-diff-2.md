# Selection distributes over difference as a query rewrite

Fix a database schema
$\mathrm{sch}$ assigning a finite set of attributes to each base relation name. The attribute
type is finite, and attribute and value equality are decidable. Let $e$ and $e'$ be
well-formed queries with constants and the same schema $S$, and let $c$ be a selection
condition all of whose attributes lie in $S$. Then the query $\sigma_c(e \setminus e')$ is
equivalent to the query $\sigma_c(e) \setminus \sigma_c(e')$: both are well-formed with the
same schema, and they have equal values on every database conforming to $\mathrm{sch}$. The
lift of `Expr.select_diff` to queries with constants.
