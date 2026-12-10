# Joins associate as a query rewrite

Fix a database schema $\mathrm{sch}$ assigning a
finite set of attributes to each base relation name. The attribute type is finite, and
attribute and value equality are decidable. Let $e$, $e'$ and $e''$ be well-formed queries
with constants, with schemas $S$, $S'$ and $S''$. Then the query $(e \bowtie e') \bowtie e''$
is equivalent to the query $e \bowtie (e' \bowtie e'')$: both are well-formed with the same
schema, and they have equal values on every database conforming to $\mathrm{sch}$. The lift of
`Expr.join_assoc` to queries with constants.
