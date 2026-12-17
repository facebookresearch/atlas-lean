# Dense message pools with bounded affine lists

Let $F$ be a finite field with $q$ elements and take messages in $F^k$. For natural numbers $e\le
k$ and $s$, put $j=\max\{k-e,0\}$. Suppose $1\le r\le q^j$ and $k(s+1)+sr\lt er$. Some pool of exactly
$q^j$ messages meets every finite candidate list inside an affine flat of dimension at most $s$ in
fewer than $r$ messages. The size loss in base-$q$ logarithmic units is $e$, and the pool need not
be linear.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §17.4, discussion before Theorem 17.4.1, pp. 364–365, uses subspace-evasive message restrictions for explicit decoding; the explicit finite inequality ensuring a pool of the stated cardinality is proved here, not an efficient construction.
