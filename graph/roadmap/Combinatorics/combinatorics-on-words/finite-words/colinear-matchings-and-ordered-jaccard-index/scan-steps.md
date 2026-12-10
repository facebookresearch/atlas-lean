# Steps of the two-pointer scan

`scanSteps u v` counts the steps of `scan u v`: it is `0`
when `u` or `v` is empty, and at heads `x` of `u` and `y` of `v` it is one more than the count
for the pair of lists that `scan` continues with.

## Sources

- H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article 4, Methods, "Putative SD detection" (linear time of the scan, after Lemma 1).
