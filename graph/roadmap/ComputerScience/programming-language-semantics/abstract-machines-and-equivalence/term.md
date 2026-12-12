# Term

Grouped de Bruijn terms for the call-by-name Krivine machine: variables, named inert
constants, a distinct fixed dummy constant, positive-arity abstraction blocks, and applications.
A variable's depth counts the enclosing blocks it skips, and its zero-based slot selects a
binder of the block it reaches. Adjacent abstraction blocks remain separate.
