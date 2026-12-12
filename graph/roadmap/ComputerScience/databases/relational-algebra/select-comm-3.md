# Selections commute as a query rewrite

Fix a database schema $\mathrm{sch}$ assigning a
finite set of attributes to each base relation name. The attribute type is finite, and
attribute and value equality are decidable. Let $e$ be a well-formed query with constants and
schema $S$, and let $c$ and $c'$ be selection conditions all of whose attributes lie in $S$.
Then the query $\sigma_c(\sigma_{c'}(e))$ is equivalent to the query
$\sigma_{c'}(\sigma_c(e))$: both are well-formed with the same schema, and they have equal
values on every database conforming to $\mathrm{sch}$. The lift of `Expr.select_comm` to
queries with constants.
