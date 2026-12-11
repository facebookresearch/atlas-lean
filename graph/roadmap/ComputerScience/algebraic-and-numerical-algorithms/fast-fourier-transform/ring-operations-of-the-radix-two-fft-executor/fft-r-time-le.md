# Ring-operation bound for the radix-two FFT

Let $R$ be a commutative ring. For every
natural number $d$, every $\omega \in R$ and every vector $x \in R^{2^d}$, the radix-two FFT of
$x$ with root $\omega$ performs at most $3 \cdot 2^d \cdot d$ ring operations, that is,
$O(n \log n)$ on $n = 2^d$ entries; at $d = 0$ it performs none.
