# Abs Step

Abstract small steps, mirroring `Cslib.IMP.Step` on abstract stores. An assignment updates
the abstract store with the abstract value of its expression. Guards are not evaluated: a
conditional steps to both of its branches, and a loop unfolds into a conditional.
