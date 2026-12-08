# NP-hardness of orienting a linear genome

The decision problem `oosLinearDec`, which
accepts the encoded OOS instances whose assembly is the linear genome
`List.ofFn (linearGenome n)` for some `n` (the unoriented points `(0, 1), …, (n - 1, n)`) and
that pass `OOSAccepts` (positively weighted orientation-imposing points on scaffolds of the
assembly, and a non-conflicting realization reaching the objective `K`), is NP-hard.

## Sources

- S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.3, Lemma 6.
