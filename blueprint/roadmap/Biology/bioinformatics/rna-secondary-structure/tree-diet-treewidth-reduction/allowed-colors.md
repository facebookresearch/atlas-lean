# Allowed colors at a child

For a node `i`, its child `j`, a coloring `f` of the bag of
`i` and an assignment map `m`, the colors allowed for `u` in the bag of `j`:

* `{orange, green}` if `u ∈ bag j` and `u ∉ bag i`;
* `{green, red}` if `u ∈ bag j ∩ bag i` and `f u = green`;
* `{orange, green}` if `u ∈ bag j ∩ bag i`, `f u = orange` and `m u = j`;
* `{red}` in every other case, including `u ∉ bag j`.

## Sources

- B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8, doi:10.1186/s13015-022-00213-z, proof of Theorem 7 (the enumeration of `f'_j(u)`).
