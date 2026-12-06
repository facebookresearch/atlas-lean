# Insert'

Exercise 10.1: `insert'` via `union` and `join`. The singleton comes
first: `union` recurses on its first argument, so this walks only the
singleton (one `split` of `t`), instead of traversing all of `t`.
