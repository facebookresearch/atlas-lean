# Binary session types

Over a set `L` of labels: output selection,
input branching, recursion, recursion variable and termination. A `Finset`
models the finite set of labels of a selection or branching, so labels are
pairwise distinct by construction. Recursion variables are de Bruijn indices
(`Nat`), with `mu` binding index `0`.
