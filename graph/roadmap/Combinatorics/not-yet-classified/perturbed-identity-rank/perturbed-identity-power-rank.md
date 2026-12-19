# Finite rank comparison for entrywise powers of a perturbed identity

Let $B$ be a symmetric real matrix of positive size $m$, with unit diagonal and off-diagonal
entries bounded in absolute value by $\varepsilon\ge0$. For any natural $t$, form $P$ by
raising each entry of $B$ to power $t$, not by matrix multiplication. Writing $r$ for the
rank of $B$, the rank of $P$ is at most the number of multisets of size $t$ on $r$ symbols,
and at least $m/(1+(m-1)(\varepsilon^t)^2)$. This is a finite estimate; no asymptotic choice
of $t$ is part of the statement.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §8.4, Exercise 8.1(2)–(3), pp. 168–169, asks for a half-rank estimate and then an asymptotic rank bound; the hint suggests entrywise powers and $\binom{r+t}{t}$. Here the upper bound counts multisets of size $t$ on $r$ symbols, and the lower bound retains the finite trace denominator at $\varepsilon^t$; the asymptotic conclusion is not asserted.
