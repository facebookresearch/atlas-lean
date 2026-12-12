# Balanced words have a letter frequency

In a balanced infinite binary word the proportion of $1$s among the first $n$ letters converges as $n$ tends to infinity.

**Proposition.** Let $x = x_0 x_1 x_2 \cdots$ be a
[balanced](is-balanced.md) infinite word over $\{0, 1\}$, and for $n \ge 1$ let $|x_0 \cdots x_{n-1}|_1$ be the
[number of $1$s](factor-ones.md) in its prefix of length $n$. Then the limit

$$
\lim_{n \to \infty} \frac{|x_0 x_1 \cdots x_{n-1}|_1}{n}
$$

exists; it lies in $[0, 1]$ and is the *frequency* of the letter $1$ in $x$.

## Depends on

- [Balanced infinite words](is-balanced.md)
- [Number of ones in a factor](factor-ones.md)

## Proof depends on

None.

## Sources

- B. Hellouin de Menibus and R. Pallen, "Two-player domino games", in *Twenty Years of Theoretical and Practical Synergies (CiE 2024)*, Lecture Notes in Computer Science 14773, pp. 139–152, Springer, 2024, doi:[10.1007/978-3-031-64309-5_12](https://doi.org/10.1007/978-3-031-64309-5_12); read in arXiv:2310.19759v2: Proposition 5 in Section 5 (Non-alternating play), stated for words over $\{A, B\}$ and the frequency of $A$, with the numbering of that version. The source refers to M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press, 2002, Chapter 2, for balanced words.
