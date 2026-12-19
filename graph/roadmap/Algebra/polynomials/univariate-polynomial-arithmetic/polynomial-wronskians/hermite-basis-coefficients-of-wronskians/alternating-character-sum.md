# Alternating character sums for Kostka numbers

**Lemma (Grosu and Grosu, Lemma 3.2).** Let $\lambda$ be a partition of $n\ge 0$, let $\lambda'$ be its conjugate, and let $\chi^\lambda$ be the irreducible character of $S_n$ indexed by $\lambda$. For $0\le k\le\lfloor n/2\rfloor$, set $\mu^{(k)}=(2^k,1^{n-2k})$, the partition with $k$ parts equal to two and $n-2k$ parts equal to one. Then

$$
\sum_{j=0}^{k}(-1)^j\binom{k}{j}\chi^\lambda(2^j1^{n-2j})=2^k K_{\lambda',\mu^{(k)}}.
$$

The character argument denotes a permutation with $j$ disjoint transpositions and $n-2j$ fixed points. The Kostka number on the right counts fillings of the diagram of $\lambda'$ with rows weakly increasing and columns strictly increasing: each of the first $k$ labels occurs twice, and each of the next $n-2k$ labels occurs once.

## Depends on

- [Character of a representation](../../../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md) gives the class function used in the sum.
- [Conjugate partition](../../../../../Combinatorics/integer-partitions/young-diagrams-statistics/compositions-conjugate-partitions-and-dominance/partition-conjugate.md) specifies the tableau shape.
- [Semistandard Young tableau of skew shape](../../../../../Combinatorics/symmetric-functions-q-analogues/symmetric-functions-and-skew-young-tableaux/skew-semistandard-young-tableau.md), with empty inner shape, supplies the filling conditions.

## Proof depends on

- The Frobenius character formula (Theorem 2.2) expresses each character value as a monomial coefficient in a product of power sums and a Vandermonde determinant.
- The elementary-to-Schur expansion (Theorem 2.1) supplies the conjugate-shape Kostka coefficient after the alternating binomial sum is rewritten in elementary symmetric polynomials.

## Sources

- Codruţ Grosu and Corina Grosu, [*The expansion of Wronskian Hermite polynomials in the Hermite basis*](https://doi.org/10.3842/SIGMA.2021.003), *SIGMA* **17** (2021), Paper 003, 14 pp. §2.1 (pp. 3–4) for the partition and tableau notation; Theorems 2.1–2.2 (p. 5) for the proof ingredients; §3, Lemma 3.2 and its proof (pp. 6–7) for the identity.
