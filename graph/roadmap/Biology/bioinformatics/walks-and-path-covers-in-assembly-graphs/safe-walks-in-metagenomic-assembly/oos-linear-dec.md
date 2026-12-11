# The OOS problem for linear genomes

`oosLinearDec` is `oosDecWith` for the condition that
the assembly is the linear genome with unknown orientations, `As = List.ofFn (linearGenome n)`
for some `n`: the unoriented points `(0, 1), (1, 2), …, (n - 1, n)` in this order.

## Sources

- S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.3, Lemma 6 and its proof.
