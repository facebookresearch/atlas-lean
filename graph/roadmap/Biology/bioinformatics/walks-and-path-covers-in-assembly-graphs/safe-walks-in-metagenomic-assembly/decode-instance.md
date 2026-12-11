# Decoding an OOS instance

`decodeInstance (A, O, K)` decodes every point of `A` and of `O`
with `decodePoint`, keeping the weights of `O` and the bound `K`; it is `none` as soon as one
point fails to decode.

## Sources

- S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.2, Problem 1.
