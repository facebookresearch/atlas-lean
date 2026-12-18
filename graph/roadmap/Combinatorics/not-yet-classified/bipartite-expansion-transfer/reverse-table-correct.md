# Exact cost and correctness of precomputed reverse incidence

Let both port systems share a finite label set and let the left vertex set be finite, with
decidable right vertex and label equality. Given a port bijection and a duplicate-free list
containing every left port, the table uses exactly $|X||K|$ forward evaluations. Searching
it by the complete right port recovers its unique left port, including the inverse label.
No constant-time inverse is implied by this fallback.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.1, p. 121, asks for explicit family transfer. This finite list-based reverse oracle and its precise preprocessing count are derived here.
