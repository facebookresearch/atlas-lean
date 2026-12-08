# Guruswami–Umans–Vadhan optimal-seed extractor from unbalanced expanders

Explicit lossless unbalanced bipartite expanders constructed via Parvaresh–Vardy codes yield explicit seeded $(k, \varepsilon)$-extractors with logarithmic seed length $O(\log(n / \varepsilon))$ extracting $(1 - \alpha) k$ bits for every min-entropy $k$.

## Statement

For every constant $\alpha \in (0, 1)$ and all integers $n \ge 2$, $k \in [1, n]$, and $\varepsilon \in (0, 1/2)$, there is an explicit seeded $(k, \varepsilon)$-extractor $\mathrm{Ext} : \{0,1\}^n \times \{0,1\}^d \to \{0,1\}^m$ with

$$
d = O\bigl(\log(n / \varepsilon)\bigr), \qquad m \ge (1 - \alpha) k,
$$

matching the Radhakrishnan–Ta-Shma seed-length lower bound up to constant factors whenever $n - k = n^{\Omega(1)}$.

## Expansion

Decompose the Guruswami–Umans–Vadhan construction into four reusable modules:

1. *Unbalanced bipartite expanders and condensers*: prove that a $(K, (1 - \varepsilon) D)$-vertex expander is equivalent to a $(k, k + d - O(1), \varepsilon)$-lossless condenser.
2. *Parvaresh–Vardy polynomial-ring condenser*: define the bipartite graph mapping $f \in \mathbb{F}_q[Y]_{<n}$ and $y \in \mathbb{F}_q$ to $(y, f(y), f^h(y), \dots, f^{h^{m-1}}(y))$ modulo an irreducible polynomial $E(Y)$ and prove its list-size and vertex-expansion bound.
3. *Block-source extraction and condenser composition*: compose the Parvaresh–Vardy condenser with block-source extractors (Leftover Hash Lemma and Raz–Reingold–Vadhan composition) to preserve entropy rate while keeping seed length $O(\log(n/\varepsilon))$.
4. *Recursive entropy amplification*: iterate extraction to recover $(1 - \alpha) k$ nearly uniform bits.

## Depends on

- [Leftover hash lemma as a strong extractor](../derandomization/leftover-hash-lemma-as-a-strong-extractor.md)
- [Guessing probability, min-entropy and collision probability](../../../../ComputerScience/cryptography/hash-functions-and-random-oracles/randomness-extraction/guessing-probability-min-entropy-and-collision.md)

## Proof depends on

- [Leftover hash lemma as a strong extractor](../derandomization/leftover-hash-lemma-as-a-strong-extractor.md)
- [Guessing probability, min-entropy and collision probability](../../../../ComputerScience/cryptography/hash-functions-and-random-oracles/randomness-extraction/guessing-probability-min-entropy-and-collision.md)

## Background

- [Radhakrishnan–Ta-Shma seed-length and entropy-loss lower bounds for extractors](radhakrishnan-ta-shma-extractor-lower-bounds.md): Seed-length lower bound $\log_2(n - k) + 2\log_2(1/\varepsilon) - O(1)$.

## Sources

- V. Guruswami, C. Umans, and S. Vadhan, "Unbalanced expanders and randomness extractors from Parvaresh–Vardy codes", *Journal of the ACM* 56(4):20:1–20:34, 2009, Theorem 1.5, [https://doi.org/10.1145/1538902.1538904](https://doi.org/10.1145/1538902.1538904).
