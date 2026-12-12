# Tight security of key-alternating ciphers

Chen and Steinberger proved that the $t$-round key-alternating (iterated Even–Mansour) cipher built from independent public random permutations is secure up to about $2^{tn/(t+1)}$ queries, and that this is tight.

**Theorem (Chen–Steinberger, 2014).** Let $P_1, \dots, P_t$ be independent uniformly random permutations of $\{0,1\}^n$, accessible in both directions to the adversary, and let $k_0, \dots, k_t$ be independent uniform $n$-bit keys. The $t$-round key-alternating cipher is

$$
E_k(x) = k_t \oplus P_t\bigl(k_{t-1} \oplus P_{t-1}(\cdots P_1(k_0 \oplus x)\cdots)\bigr).
$$

Every adversary making at most $q$ queries in total to $E_k^{\pm 1}$ and to the $P_i^{\pm 1}$ distinguishes $E_k$ from an independent uniformly random permutation with advantage $O(q^{t+1}/2^{tn})$ (with constants depending on $t$), so security holds up to $q \approx 2^{tn/(t+1)}$ queries; conversely, there is a generic attack with $O(2^{tn/(t+1)})$ queries, so the bound is tight up to constants.

## Expansion

Apply the H-coefficient technique to transcripts of construction and permutation queries. Bad transcripts are those in which some construction query can be completed into a chain of $t$ permutation queries consistent with the keys; the probability of such a chain is bounded by a careful counting of paths in the graph of queries, giving $O(q^{t+1}/2^{tn})$. For good transcripts, the ratio of real to ideal probabilities is shown to be at least $1 - O(q^{t+1}/2^{tn})$ by counting completions of the partial permutations.

Key unstated prerequisites needed before this node is ready for formalization:

- The Even–Mansour cipher and its ideal-permutation security.
- Patarin's H-coefficient technique.
- Strong pseudorandom permutations and the ideal-permutation model.

## Depends on

- [Strong pseudorandom permutation](../block-ciphers-and-strong-prps/strong-pseudorandom-permutation.md)

## Proof depends on

- [Even–Mansour is a strong PRP in the random permutation model](../block-ciphers-and-strong-prps/even-mansour-security.md)

## Sources

- S. Chen and J. Steinberger, "Tight Security Bounds for Key-Alternating Ciphers", Advances in Cryptology – EUROCRYPT 2014, LNCS 8441, 327–350, [https://doi.org/10.1007/978-3-642-55220-5_19](https://doi.org/10.1007/978-3-642-55220-5_19) (main theorem on tight security of key-alternating ciphers).
