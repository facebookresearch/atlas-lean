# Asymptotic number of representations by coprime generators

Let $r\ge1$ and let $\omega_1,\dots,\omega_r$ be pairwise distinct positive integers whose greatest common divisor is $1$. Write $d(n;\omega_1,\dots,\omega_r)$ for the number of $r$-tuples $(x_1,\dots,x_r)$ of natural numbers with $x_1\omega_1+\dots+x_r\omega_r=n$, that is, the number of partitions of $n$ all of whose parts lie in $\{\omega_1,\dots,\omega_r\}$. Then, as $n\to\infty$ through the natural numbers,

$$
d(n;\omega_1,\dots,\omega_r)\sim\frac{n^{r-1}}{\omega_1\omega_2\cdots\omega_r\,(r-1)!}.
$$

For $r=1$ the hypothesis forces $\omega_1=1$, and both sides equal $1$.

## Depends on

- [Number of representations by a vector of generators](../../../../../NumberTheory/numerical-semigroups/generalized-frobenius-numbers/frobenius-rep-count.md)

## Proof depends on

- [Leading coefficient terms from dominant poles](dominant-pole-leading-terms.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, §IV.5.1, Example IV.6 (product generating function for a general set, p. 257; argument pp. 257–258) and Proposition IV.2 (p. 258); denumerants and the rationality of their generating function in §I.3, Example I.5, p. 43.
