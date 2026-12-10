# Ordered Jaccard index equals the Jaccard index without crossings

For lists `u` and `v`
such that `u` has no repeated entry and the set `matchPairs u v` of all index pairs of equal
entries is colinear, `orderedJaccard u v = jaccardIndex u.toFinset v.toFinset`.

## Sources

- H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article 4, Methods, "Putative SD detection", Lemma 1 and its proof.
