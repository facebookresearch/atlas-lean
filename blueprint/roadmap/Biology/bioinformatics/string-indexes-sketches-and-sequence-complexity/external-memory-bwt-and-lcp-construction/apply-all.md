# Applying a mutation history

`applyAll es s` applies the point edits of `es` to `s` from
first to last: `applyAll [] s = s` and `applyAll (e :: es) s = applyAll es (e.apply s)`.

## Sources

- H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article 4, Methods, "SD error model" (paralogs mutated independently after the copy event).
