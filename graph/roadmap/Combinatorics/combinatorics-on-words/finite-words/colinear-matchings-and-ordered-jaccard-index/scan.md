# Two-pointer scan for shared entries

`scan u v` walks through `u` and `v` together and
counts matches. It is `0` when `u` or `v` is empty. At heads `x` of `u` and `y` of `v`, it counts
a match and drops both heads when `x = y`; otherwise it drops `y` when `x` occurs in the rest of
`v`, and drops `x` when it does not.

## Sources

- H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article 4, Methods, "Putative SD detection" (a simple scan through `s` and `s'` at the same time, after Lemma 1).
