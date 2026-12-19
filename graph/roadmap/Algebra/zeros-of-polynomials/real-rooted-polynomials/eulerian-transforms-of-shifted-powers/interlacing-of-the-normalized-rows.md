# Weak interlacing within each normalized row

Fix $0<q\le1$ and take the normalized first-letter polynomials $p_{n,i}$ for this shift. For every $n\ge1$ they form an interlacing sequence of nonzero polynomials with nonnegative coefficients. That is, all their zeros are real and, for $1\le i\le j\le n$, the polynomial $p_{n,i}$ interlaces $p_{n,j}$.

Explicitly, write the roots of these two polynomials in decreasing order with multiplicities as $r_1\ge\cdots\ge r_d$ and $s_1\ge\cdots\ge s_e$, respectively. Then $d\le e\le d+1$, $s_k\ge r_k$ for $1\le k\le d$ and $r_k\ge s_{k+1}$ whenever $1\le k\le d$ and $k+1\le e$.

## Depends on

- [Normalized first-letter polynomials for a fixed shift](normalized-first-letter-recurrence.md)
- [Real-rooted polynomials](../is-real-rooted.md)
- [Testing interlacing by two compatible pairs](../../interlacing-families-of-polynomials/testing-interlacing-by-two-compatible-pairs.md) for the directed weak root order, including equal degrees; the compatibility criterion is not assumed.

## Proof depends on

- [Well-founded induction](../../../../Order/ordered-sets/well-founded-induction.md)
- The polynomial matrix test for preserving interlacing sequences with nonnegative coefficients (Theorem 4.3), including its two-by-two tests for every $\lambda,\mu>0$.

## Expansion

Start with the singleton row and check the transition to size two directly. For subsequent rows express the recurrence as matrix multiplication. Separate the six kinds of two-by-two blocks with entries in $\{1,t\}$ from the two kinds containing $t+q$. Check the two factorizations on p. 9 and the root order for each factor, allowing $1-q=0$.

## Sources

- Petter Brändén and Katharina Jochemko, [*The Eulerian transformation*](https://arxiv.org/pdf/2103.00890v2), §4, interlacing conventions and Theorem 4.3, pp. 7–8, and the row claim and matrix calculation in the proof of Theorem 4.4, pp. 8–9. The [arXiv listing](https://arxiv.org/abs/2103.00890v2) states the paper was accepted to *Transactions of the American Mathematical Society* (arXiv:2103.00890v2, listing read 19 December 2026).
