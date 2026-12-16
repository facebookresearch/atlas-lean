# Power and exact operation count

For a field $F$, monic $f\in F[X]$, and natural $e$,
the residue is $X^e\bmod f$. The count is the number of binary digits plus the number of set
bits; for $e=0$ both are zero.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, Appendix D, §D.7.3, Lemma D.7.5, p. 538. The proof uses repeated squaring with logarithmically many multiplications. The exact digit-length plus popcount count for this loop, including zero cost at e=0, is proved here.
