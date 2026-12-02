# Cellular Automaton

A `d`-dimensional cellular automaton: a finite set `S` of states (a type
with a `Finite` instance), a neighbourhood vector of `n` distinct offsets in
`ℤ^d`, and a local rule `f : S^n → S`. Algorithms receive `S`, `N` and `f`.
