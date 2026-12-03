# The fresh query at counter `p`

In the run `runLazy t d n T c`, the query asked when the
counter is `p`, provided the run gets there, asks a query there, and that query is fresh: the
table at that moment does not record it (from the empty table: no earlier query asked it).
Otherwise `none`.
