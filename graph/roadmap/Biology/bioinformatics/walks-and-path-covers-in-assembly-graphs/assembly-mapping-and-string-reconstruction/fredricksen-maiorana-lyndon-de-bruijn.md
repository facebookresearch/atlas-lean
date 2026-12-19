# Fredricksen-Maiorana Lyndon-word construction of de Bruijn sequences

Concatenating, in lexicographic order, all Lyndon words over a k-letter alphabet whose lengths divide n produces a de Bruijn sequence of order n, in fact the lexicographically least one.

Let $\Sigma=\{0,1,\dots,k-1\}$ with $k\ge2$ ordered naturally, and let $n\ge1$. A Lyndon word is a nonempty word strictly smaller than all its proper rotations; list the Lyndon words whose length divides $n$ in increasing lexicographic order as $\ell_1<\ell_2<\cdots<\ell_N$. A cyclic word of length $k^n$ is a de Bruijn sequence of order $n$ if every word of length $n$ over $\Sigma$ occurs in it exactly once cyclically.

**Theorem (Fredricksen–Maiorana, 1978).** Under the hypotheses above, the concatenation below is a de Bruijn sequence of order $n$, and it is the lexicographically smallest one:

$$
\ell_1\ell_2\cdots\ell_N\ \text{has length }k^n\ \text{and contains every word of }\Sigma^n\ \text{exactly once cyclically}.
$$

The length count is $\sum_{d\mid n}d\,L_k(d)=k^n$, where $L_k(d)$ is the number of Lyndon words of length $d$; the construction can be generated in constant amortized time per symbol.

## Depends on

- [De Bruijn sequence of order `n`](../../../../Combinatorics/combinatorics-on-words/finite-words/de-bruijn-sequences/is-de-bruijn.md)

## Proof depends on

- [Witt's formula for the number of Lyndon words of given content](../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/card-lyndon-words-of-content-eq-witt-mul.md)
- [Lyndon words are primitive](../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word-of-is-lyndon-word.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Lyndon words, necklaces and their lexicographic generation.
2. Proof that the concatenation contains every length-n word exactly once cyclically.
3. Lexicographic minimality and generation complexity.

## Sources

- [H. Fredricksen and J. Maiorana, *Necklaces of beads in k colors and k-ary de Bruijn sequences*, Discrete Mathematics (1978)](https://doi.org/10.1016/0012-365x(78)90002-x)
