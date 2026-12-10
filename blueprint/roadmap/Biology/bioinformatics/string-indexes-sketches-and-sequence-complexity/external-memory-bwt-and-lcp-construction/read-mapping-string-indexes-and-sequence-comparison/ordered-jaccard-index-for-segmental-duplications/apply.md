# Applying a point edit

`e.apply s` is `s.set i a` for `substitute i a`,
`s.insertIdx i a` for `insert i a` and `s.eraseIdx i` for `delete i`. Lean's list operations
leave `s` unchanged when the position is out of range: `i ≥ s.length` for a substitution or a
deletion, and `i > s.length` for an insertion.

## Sources

- H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article 4, Methods, "Preliminaries" and "SD error model".
