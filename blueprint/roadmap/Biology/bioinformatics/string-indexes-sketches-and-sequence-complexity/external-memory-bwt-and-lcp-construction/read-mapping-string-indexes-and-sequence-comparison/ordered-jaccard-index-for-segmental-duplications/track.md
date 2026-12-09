# Position map of a point edit

`e.track p` follows position `p` through the edit `e`. For
`substitute i a` it is `some p`. For `insert i a` it is `some p` if `p < i` and `some (p + 1)`
otherwise. For `delete i` it is `some p` if `p < i`, `none` if `p = i` and `some (p - 1)` if
`p > i`.

## Sources

- H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article 4, Methods, "Preliminaries" and "SD error model".
