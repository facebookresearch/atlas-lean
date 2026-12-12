# The kernel subtyping search with fuel

With no fuel the search fails. Otherwise it
follows the rules of `ASub` in order: `top` on the right succeeds; a variable is a subtype of
itself, and otherwise of what its bound is a subtype of; arrows compare domains
contravariantly and codomains covariantly; sums compare covariantly; and two quantifiers
succeed when their bounds are equal by `tyBEq` and their bodies, opened at a variable fresh for
the context and both bodies and bound to that bound, are related. The type of variables `Var`
has a fresh name for every finite set.
