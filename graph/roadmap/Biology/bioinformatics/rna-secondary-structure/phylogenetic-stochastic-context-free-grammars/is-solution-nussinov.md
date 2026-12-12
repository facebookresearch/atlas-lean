# Base-pair maximization on a grammar for the Nussinov recursion yields the Nussinov value

For a decidable complementarity relation `pair` and a minimum hairpin size `m`, take the signature
`nil : {ε} → Ans`, `skip : A × Ans → Ans` and `pair : A × Ans × A × Ans → Ans`; the tree grammar
`s → nil(ε) | skip(base, s) | pair(base, s, base, s)`, in which `ε` accepts the empty word, `base` a
single letter, and `pair` needs complementary bases around a first `s` of at least `m` letters (the
first base is unpaired, or paired with a later base, as in the Nussinov recursion); and base-pair
maximization: `nil = 0`, `skip(a, x) = x`, `pair(a, x, b, y) = 1 + x + y` and the objective
returning the maximum. Then for every word `w`, the list `[nussinov pair m w]` solves the instance
`w`: the Nussinov value is the largest value of a tree of the search space.

## Sources

- P. Steffen and R. Giegerich, *Versatile and declarative dynamic programming using pair algebras*, BMC Bioinformatics 6 (2005), 224, section "Algebraic dynamic programming by example" (base-pair maximization by Nussinov's algorithm), where the source uses its grammar `nussinov78`; this grammar follows the Nussinov recursion instead; proved here.
