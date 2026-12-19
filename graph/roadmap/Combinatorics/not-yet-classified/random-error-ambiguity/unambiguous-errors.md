# Unambiguous error patterns

Let $C$ be a code in $A^n$ over a finite additive alphabet,
$c$ the transmitted codeword, $r$ a natural radius, and $E$ a set of allowed error words of
weight at most $r$. Keep the errors $z\in E$ for which the closed radius-$r$ ball around $c+z$
contains at most one codeword. It contains $c$ under the stated assumptions, so this means
exactly one. Sampling uniformly from nonempty $E$ gives each of its patterns equal probability.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.24(1), p. 159; The exercise asks when another candidate is present near the corrupted word. Here unambiguous errors are defined inside a specified support set of weight at most r; the transmitted word is then itself in the closed decoding ball.
