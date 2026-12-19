# Two-row error bound

For $n$ independent row laws on a finite output alphabet, let $E_i$ be the error event in
row $i$. If every row error probability is at most $\delta$, any failure set $B$ requiring
at least two erroneous rows has probability at most $\binom n2\delta^2$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.13(3), p. 131. Its hint asks for a squaring inequality for Hamming products. Here the binomial(n,2) bound is proved for arbitrary independent row laws and any event requiring two failed rows.
