# Subtyping relations

`R` is a subtyping relation when every `(T, S)` in
`R` satisfies the four simulation clauses: (1) if `T = end` then some unfolding
of `S` is `end`; (2) if `T` is a selection over `I` then some unfolding of `S`
is a well-formed input context filled with selections over `J k ⊇ I`, with
continuations related through the same context; (3) if `T` is a branching over
`I` then some unfolding of `S` is a branching over `J ⊆ I` with related
continuations; (4) if `T = mu T'` then `(T'{T / 0}, S)` is in `R`. Free
variables impose no constraint, since no clause matches them.
