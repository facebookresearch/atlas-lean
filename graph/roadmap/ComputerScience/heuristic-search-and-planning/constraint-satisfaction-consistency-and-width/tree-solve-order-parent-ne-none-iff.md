# Orderings of width at most one are backtrack-free

Let `P` have finitely many variables
and an inhabited value type, symmetric constraints and no arc joining a variable to itself, and
let `d` be an ordering of width at most one. For all finite domains, which may be empty, and any
selector that picks a member of each nonempty candidate set and returns `none` on the empty set,
the tree-CSP algorithm along `d`, each variable's parent being its earlier neighbor, succeeds
exactly when `P` has a solution within the domains.
