# Size of a maximum colinear k-mer matching

`orderedKmerMatch k s s'` is
`colinearMatchSize (kmers k s) (kmers k s')`, the quantity `s ⊛ s'` of the source; entry `i` of
`kmers k s` is the `k`-mer `(s.drop i).take k` that starts at position `i` of `s`.

## Sources

- H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article 4, Methods, "Putative SD detection" (colinear `k`-mer matching and the operation `⊛`).
