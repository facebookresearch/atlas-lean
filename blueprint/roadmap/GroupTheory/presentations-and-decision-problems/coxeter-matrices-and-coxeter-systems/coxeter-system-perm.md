# Coxeter System Perm

The symmetric group `Equiv.Perm (Fin (n + 1))` as a Coxeter system of type `CoxeterMatrix.A n`,
transported along `groupAMulEquivPerm n`. Its simple reflections are the adjacent transpositions
(`coxeterSystemPerm_simple`), so Mathlib's length and inversion API for Coxeter systems applies to
permutations.
