# Truth Functionally Complete Connectives Feasible

Some set `D` of connectives, each defined by an expression of `C` under a substitution
`s : U → {a, b}`, is truth-functionally complete: for every arity `m ≥ 1`, every `m`-ary truth
function `f` is computed by a one-output CSLib circuit whose gates are the members of `D` (the
operation symbol `k : Fin D.length` has arity `2` and is interpreted by `D.get k`).
