# The OOS problem for circular genomes

`oosCircularDec` is `oosDecWith` for the condition
that the assembly is the circular genome with unknown orientations on the scaffolds
`0, …, n + 2` for some `n`: the list of the points of `circularGenome n`, relabeled by `Fin.val`,
that is, `(0, 1), (1, 2), …, (n + 1, n + 2)` followed by `(0, n + 2)`.

## Sources

- S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.3, Lemma 7 and its proof.
