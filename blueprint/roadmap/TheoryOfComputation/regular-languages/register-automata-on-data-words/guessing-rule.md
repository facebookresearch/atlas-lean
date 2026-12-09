# Guessing Rule

A transition rule `(p, s, φ, st, gs, q)` of a register automaton with guessing and `r`
registers. The guard `φ` is a quantifier-free formula over the old registers (register variables
`i.castSucc`), the guessed atom `y` (register variable `Fin.last r`), and the current input atom
(the distinguished variable).
