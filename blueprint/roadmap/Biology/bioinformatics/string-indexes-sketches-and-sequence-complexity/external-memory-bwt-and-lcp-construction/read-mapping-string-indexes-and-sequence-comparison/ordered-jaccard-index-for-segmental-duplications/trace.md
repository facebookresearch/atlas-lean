# Descendant position under a mutation history

`trace es p` follows position `p` through
the edits of `es` from first to last: `trace [] p = some p` and
`trace (e :: es) p = (e.track p).bind (trace es)`.

## Sources

- H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article 4, Methods, "SD error model" and "Putative SD detection", proof of Lemma 1.
