# Security classification of the PGV block-cipher-based hash functions

Black, Rogaway and Shrimpton analyzed the 64 ways of building a compression function from one call to an ideal block cipher and proved matching upper and lower bounds for collision resistance and one-wayness of the iterated hashes of the 20 schemes that are secure.

**Theorem (Black–Rogaway–Shrimpton, 2002).** Fix $n \ge 1$ and let $\mathrm{Bloc}(n, n)$ be the set of all block ciphers $E : \{0,1\}^n \times \{0,1\}^n \to \{0,1\}^n$, with $E$ drawn uniformly (the ideal-cipher model) and the adversary given oracle access to $E$ and $E^{-1}$. For $i \in \{1, \dots, 20\}$ let $f_i$ be the $i$-th of the twenty Preneel–Govaerts–Vandewalle compression functions $f_i^E : \{0,1\}^n \times \{0,1\}^n \to \{0,1\}^n$ singled out in the paper, and let $H_i$ be its Merkle–Damgård iteration on messages in $(\{0,1\}^n)^+$ from a fixed initial value $h_0$. For a hash function $H$ let $\mathrm{Adv}^{\mathrm{coll}}_H(q)$ be the maximum, over adversaries making $q$ oracle queries in total, of the probability of outputting $M \ne M'$ with $H^E(M) = H^E(M')$, and let $\mathrm{Adv}^{\mathrm{inv}}_H(q)$ be the maximum probability of finding a preimage of a uniformly random range point $\sigma$. Then for every $q \ge 1$: (a) for the group-1 schemes $i \in [1..12]$, $\mathrm{Adv}^{\mathrm{coll}}_{H_i}(q) \le q(q+1)/2^n$ and $\mathrm{Adv}^{\mathrm{inv}}_{H_i}(q) \le q/2^{n-1}$; (b) for the group-2 schemes $i \in [13..20]$, $\mathrm{Adv}^{\mathrm{coll}}_{H_i}(q) \le 3q(q+1)/2^n$, and $\mathrm{Adv}^{\mathrm{inv}}_{H_i}(q) \le 9(q+3)^2/2^n$ for $q > 1$. Conversely there are adversaries showing these bounds tight up to constants in the stated ranges: $\mathrm{Adv}^{\mathrm{coll}}_{H_i}(q) \ge 0.039 (q-1)(q-3)/2^n$ for $i \in [1..4]$ and even $q \le 2^{(n-1)/2}$; $\mathrm{Adv}^{\mathrm{coll}}_{H_i}(q) \ge 0.3\, q(q-1)/2^n$ for $i \in [5..20]$ and $q \le 2^{n/2}$; $\mathrm{Adv}^{\mathrm{inv}}_{H_i}(q) \ge 0.4\, q/2^n$ for $i \in [1..4]$ and $q \le 2^{n-2}$; $\mathrm{Adv}^{\mathrm{inv}}_{H_i}(q) \ge 0.6\, q/2^n$ for $i \in [5..12]$ and $q \le 2^n - 1$; and $\mathrm{Adv}^{\mathrm{inv}}_{H_i}(q) \ge 0.15\, q^2/2^n$ for $i \in [13..20]$ and even $q \le 2^{n/2}$.

## Expansion

The group-1 upper bounds follow from bounds of the same form for the compression functions themselves, where a collision also counts if some output equals $h_0$, combined with the Merkle–Damgård composition lemma in the black-box model. For a group-1 compression function each oracle query determines at most one new compression output, which is close to uniform given the previous transcript, so the probability that the $j$-th query completes a collision is at most about $j/2^n$. The group-2 compression functions are not collision resistant, and their iterated hashes are analyzed directly through a graph whose vertices are oracle query triples and whose arcs record chaining, bounding the probability that the adversary's queries contain two distinct paths from $h_0$ to a common value. The lower bounds are explicit attacks: birthday attacks for collisions and generic search (or a meet-in-the-middle attack for group 2) for inversion.

Key unstated prerequisites needed before this node is ready for formalization:

- The ideal-cipher model with forward and inverse queries and the query-counting advantage measures.
- The table of the 64 PGV schemes and the classification into group 1 and group 2.
- The Merkle–Damgård composition lemma for collision and inversion resistance in the black-box model.

## Depends on

- [Ideal cipher model](../../security-games/probabilistic-oracle-programs/ideal-cipher-model.md)

## Proof depends on

- [Davies–Meyer is collision resistant in the ideal cipher model](../hash-constructions-and-idealized-models/davies-meyer-collision-resistance.md)
- [Ideal cipher model](../../security-games/probabilistic-oracle-programs/ideal-cipher-model.md)

## Sources

- J. Black, P. Rogaway and T. Shrimpton, "Black-Box Analysis of the Block-Cipher-Based Hash-Function Constructions from PGV", Advances in Cryptology – CRYPTO 2002, LNCS 2442, 320–335, [https://doi.org/10.1007/3-540-45708-9_21](https://doi.org/10.1007/3-540-45708-9_21) (Theorems 3.1, 4.1, 5.1, 5.3, 6.1, 6.4, 6.6, 6.7 and 6.8, numbered as in the full version).
