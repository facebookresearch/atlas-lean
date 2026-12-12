# Assignments built by appending values

For `w : Fin 0 → Bool` and `a b c : Bool`, appending
`a`, `b`, `c` with `Fin.snoc` gives the matrix literal:
`Fin.snoc (Fin.snoc (Fin.snoc w a) b) c = ![a, b, c]` as a function `Fin 3 → Bool`.
