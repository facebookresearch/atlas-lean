# Objective of the linear genome

For strands `σ` and orientation-imposing points `O` whose
scaffolds lie among `0, …, n`, the OOS objective of `linearRealization n σ` is the total weight
of the points `O l` such that `(σ (O l).fst, σ (O l).snd)` is a realization of `O l`. For an
oriented point `(a, b)` on `(x, y)` this is the conjunction `σ x = a ∧ σ y = b`, a clause of
MAX 2-DNF on the strands.

## Sources

- S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.3, Lemma 6 and its proof.
