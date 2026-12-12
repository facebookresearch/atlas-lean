# The closure-analysis constraints of a program

For a program `P`, `constraints P` contains
`mem l (node l)` for every abstraction `lam x b l` of `P`, and, for every application
`app e₁ e₂ l` of `P` and every abstraction `lam x b l'` of `P`, the constraints
`cond l' e₁.tok e₂.tok (var x)` and `cond l' e₁.tok b.tok (node l)`: if the operator may evaluate
to the abstraction labelled `l'`, the argument flows into its parameter and the values of its
body are among the results of the application (Møller and Schwartzbach, *Static Program
Analysis*, §9.1).
