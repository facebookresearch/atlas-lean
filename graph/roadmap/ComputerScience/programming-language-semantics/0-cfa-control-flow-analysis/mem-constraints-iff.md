# Membership in the constraints of a program

A constraint `c` belongs to `constraints P`
if and only if `c = mem l (node l)` for some abstraction `lam x b l` of `P`, or `c` is one of
`cond l' e₁.tok e₂.tok (var x)` and `cond l' e₁.tok b.tok (node l)` for some application
`app e₁ e₂ l` and some abstraction `lam x b l'` of `P`.
