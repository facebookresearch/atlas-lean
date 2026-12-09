# Semantics

The semantics of a polynomial interpretation on the positive integers consists of symbol
operations, term polynomials, and a strict comparison satisfying the following laws. For each
function symbol `f` of arity `n` and each positive integer tuple `a`, the operation returns the
positive integer `P_f(a)`. The polynomial of a variable is `P_x = X_x`; for an application,
`P_{f(t₁,…,tₙ)} = P_f(P_{t₁},…,P_{tₙ})`. For terms `s` and `t` over the same variables, `s` exceeds
`t` if and only if `P_s(a) > P_t(a)` for every assignment `a` of positive integers to those
variables.
