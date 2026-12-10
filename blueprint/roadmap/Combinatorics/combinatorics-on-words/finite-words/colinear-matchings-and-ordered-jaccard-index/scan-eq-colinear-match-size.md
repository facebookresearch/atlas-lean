# The two-pointer scan computes the maximum colinear matching

For lists `u` and `v` such
that neither `u` nor `v` has a repeated entry and the set `matchPairs u v` of all index pairs of
equal entries is colinear, `scan u v = colinearMatchSize u v`.

## Sources

- H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article 4, Methods, "Putative SD detection" (computing `s ⊛ s'` by a simple scan, after Lemma 1).
