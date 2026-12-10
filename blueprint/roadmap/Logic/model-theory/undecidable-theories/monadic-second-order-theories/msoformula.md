# MSOFormula

Formulas of `MSO(r)` with `n` individual variables and `m` set variables in scope
(de Bruijn `Fin` indices, so each sort has countably many variables). The first-order
atoms are equality and the binary `r`-atom, reusing the frame-language relation symbols
`Cslib.Modal.FrameRelations` (at arity 2 the only symbol); membership atoms `P(x)` add
the monadic second order. `⊥` and `→` generate the Boolean connectives, and `all` /
`allSet` quantify over the two sorts.
