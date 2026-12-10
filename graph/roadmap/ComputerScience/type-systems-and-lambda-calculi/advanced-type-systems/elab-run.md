# Running the elaboration

`elabRun n k Γ σ τ`: at most `k` elaboration steps from
`Γ ⊢ σ ≤ τ` reach a statement whose right side is `⊤`. The fuel `k` bounds the run, so `false` at
one fuel does not refute subtyping. On well-formed fragment statements, `sub_iff_elabRun` says
that subtyping holds exactly when some fuel succeeds. On other inputs the two can disagree: an
unbound variable against `⊤` succeeds with no fuel although it is not a subtype of `⊤` in the
empty context, and an arrow type is a subtype of itself although `elabStep` has no arrow case.
The check `isStmt` reads the shape of a statement only, not its well-formedness.
