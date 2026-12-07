# Selection commutes with projection as a query rewrite

Fix a database schema
$\mathrm{sch}$ assigning a finite set of attributes to each base relation name. The attribute
type is finite, and attribute and value equality are decidable. Let $e$ be a well-formed query
with constants and schema $S$, let $T \subseteq S$, and let $c$ be a selection condition all
of whose attributes lie in $T$, so the projection keeps them. Then the query
$\sigma_c(\pi_T(e))$ is equivalent to the query $\pi_T(\sigma_c(e))$: both are well-formed
with the same schema, and they have equal values on every database conforming to
$\mathrm{sch}$. The lift of `Expr.select_project` to queries with constants.
