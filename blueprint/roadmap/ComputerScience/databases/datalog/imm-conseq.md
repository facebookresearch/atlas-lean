# Imm Conseq

The operator of a program `P` with input `I`: `K ↦ I ∪ P.conseq K`, the facts of `I`
together with the immediate consequences of the rules of `P` on `K`. Baking in `I` is what lets
the `OrderHom.lfp` and Kleene iteration theorems apply with no hypothesis on the relations of
`I`, unlike `Program.T P` above.
