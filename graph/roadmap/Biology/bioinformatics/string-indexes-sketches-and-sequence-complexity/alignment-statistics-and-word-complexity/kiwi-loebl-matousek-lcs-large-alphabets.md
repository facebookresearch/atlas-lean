# Kiwi-Loebl-Matousek LCS constant for large alphabets

For two independent uniform random strings over a k-letter alphabet, the Chvátal–Sankoff constant, the limiting fraction of letters in a longest common subsequence, is asymptotic to 2 divided by the square root of k as k grows.

For $k\ge2$ let $A,B$ be independent uniform random strings of length $n$ over a $k$-letter alphabet, let $L_n$ be the length of a longest common subsequence, and let $\gamma_k=\lim_{n\to\infty}\mathbb E[L_n]/n$, which exists by superadditivity.

**Theorem (Kiwi–Loebl–Matoušek, 2005).** Under the hypotheses above,

$$
\lim_{k\to\infty}\gamma_k\sqrt{k}=2,
$$

This confirms the Sankoff–Mainville conjecture. The limit $\gamma_k$ exists by superadditivity of $\mathbb E[L_n]$, by the same argument as for binary strings. The proof couples common subsequences for large alphabets with increasing chains among random points and uses the Vershik–Kerov and Logan–Shepp theorem that the longest increasing subsequence of a uniform random permutation of $N$ elements, divided by $\sqrt N$, converges to $2$ in probability.

## Depends on

- [Longest common subsequence length is a Needleman–Wunsch instance](../../sequence-alignment/pairwise-sequence-alignment/longest-common-subsequence-length-eq-nw.md)

## Proof depends on

- [Superadditivity of the expected LCS length](../../../../Combinatorics/probabilistic-combinatorics/chv-tal-sankoff-constant/expected-lcslength-superadditive.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Chvatal-Sankoff constants and superadditivity of the expected LCS length.
2. Coupling common subsequences with increasing paths in random point sets.
3. Upper and lower bounds yielding gamma_k sqrt(k) -> 2.

## Sources

- [M. Kiwi, M. Loebl and J. Matousek, *Expected length of the longest common subsequence for large alphabets*, Advances in Mathematics (2005)](https://doi.org/10.1016/j.aim.2004.10.012)
