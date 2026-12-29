# A search bound for the orbit problem of integer matrices

Let $N$, $a$ and $b$ be natural
numbers. Let $A$ be a square matrix with integer entries whose size is at most $N$ and whose entries
have absolute value at most $a$, and let $v$ and $w$ be vectors with integer entries of absolute
value at most $b$. Put $Q = (2N)!$ and $B = (Na + 1)^{NQ} b$. Then $w$ lies on the orbit
$\{A^k v : k \in \mathbb{N}\}$ of $v$ if and only if $A^k v = w$ for some natural number
$k \le N (Q (2^N B + 1) + 1)$.

## Sources

- R. Kannan and R. J. Lipton, *Polynomial-time algorithm for the orbit problem*, Journal of the ACM 33 (1986), 808–821, for the orbit problem and its decidability. Formalized here, with an explicit bound for $k$.
