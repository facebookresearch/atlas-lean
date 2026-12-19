# Reconstruction from all subset sums

Let $n$ be a natural number and $E \ge 0$ a real number. Suppose that for every database $d \in \{0,1\}^n$ a mechanism supplies real answers to all $2^n$ subset-sum queries, always with distortion at most $E$. The answers may come from a single release or depend on random choices and earlier queries.

An adversary collects one answer per query. It searches the $2^n$ binary words of length $n$ in a fixed order independent of $d$, returning the first word $c$ for which the saved answers have distortion at most $E$ on $c$.

This search always returns a word. For every $d$ and every table of answers the mechanism can give on $d$, the returned word satisfies

$$
\bigl|\{i \in \{0,\ldots,n-1\} : c_i \ne d_i\}\bigr| \le 4E.
$$

For $n>0$ the fraction of disagreements is at most $4E/n$; for $n=0$ the search returns the empty word. A family of such mechanisms with $E=E(n)=o(n)$ is blatantly non-private.

## Depends on

- [Binary word](../word.md)
- [Subset-sum query](../subset-sum-query.md)
- [Distortion](../has-distortion.md)
- [Blatant non-privacy](../blatant-non-privacy-and-distortion-of-subset.md)

## Proof depends on

- [Disagreements by bit value for two consistent databases](disagreements-by-bit.md)

## Sources

- C. Dwork and A. Roth, [*The Algorithmic Foundations of Differential Privacy*](https://www.cis.upenn.edu/~aaroth/Papers/privacybook.pdf), Foundations and Trends in Theoretical Computer Science 9(3–4), 2014, §8.1, pp. 159–160, Definition 8.1 (sublinear disagreement), Theorem 8.1 and its proof (exhaustive search and the $4E$ bound); §8.3, p. 170 (attribution to Dinur and Nissim).
- I. Dinur and K. Nissim, [*Revealing information while preserving privacy*](https://doi.org/10.1145/773153.773173), PODS 2003, Definitions 2 and 3 and Theorem 2 with its proof, pp. 204–205 (not read; unverified).
