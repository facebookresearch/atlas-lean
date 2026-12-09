# Zuker's recursion with sparsified multiloops

`V(i, j)` is the least of the hairpin energy,
the interior-loop energies `I(i, j, k, l) + V(k, l)` over all inner pairs and the multiloop energy
`a + ŴM²(i + 1, j - 1)` when `(i, j)` can close a loop, and `⊤` otherwise. The branch penalty of the
closing pair is part of `a` in `LoopEnergy`.

## Sources

- S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient calculation of the MFE" (recursion for `V`) and Lemma 1.
