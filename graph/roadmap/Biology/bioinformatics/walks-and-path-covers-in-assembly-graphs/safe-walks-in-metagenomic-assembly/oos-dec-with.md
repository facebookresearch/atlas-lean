# Decision problem of a restricted OOS problem

For a condition `P` on decoded instances,
`oosDecWith P` accepts a bitstring exactly when it decodes, with the canonical bitstring encoding
of `OOSInstance`, to an instance whose points all decode to `As`, `Os` and the bound `K` with
`P As Os` and `OOSAccepts As Os K`; every other bitstring is rejected.

## Sources

- S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.3.
