# Instantiated bodies of closed abstractions are closed

When a fresh name can be chosen
outside every finite set of names (`HasFresh Var`) and names have decidable equality, if the
abstraction `λ. M` and the term `P` are closed, then the body `M` instantiated with `P` is
closed.
