# Forests are backtrack-free

Let `P` have finitely many variables and an inhabited value
type `D`, symmetric constraints, no arc joining a variable to itself, and an acyclic simple
constraint graph. Fix a selector that picks a member of each nonempty candidate set and returns
`none` on the empty set. Then there are a parent map and a root-first order for it such that
every arc joins a variable and its parent and, for all finite domains, which may be empty, the
tree-CSP algorithm succeeds exactly when `P` has a solution within the domains.
