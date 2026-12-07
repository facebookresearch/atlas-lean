# Fermat factoring of RSA moduli with close primes

For every RSA key with distinct primes
$p$ and $q$ and modulus $N = pq$,
$0 < \frac{p + q}{2} - \sqrt{N} < \frac{(p - q)^2}{8 \sqrt{N}}$, with the real square root.
If moreover $p$ and $q$ are odd and $|p - q| < 2 N^{1/4}$, with the real fourth root, then
$A = \lceil \sqrt{N} \rceil$ equals $\frac{p + q}{2}$, the roots of $X^2 - 2AX + N$ in
$\mathbb{Z}$, counted with multiplicity, are $p$ and $q$, and $F(N) = (\min(p, q), \max(p, q))$.
Here $F$ is the first step of Fermat's method: it maps a natural number $M$ to
$(A_M - b_M, A_M + b_M)$, where $A_M = \lceil \sqrt{M} \rceil$ and
$b_M = \lfloor \sqrt{A_M^2 - M} \rfloor$. Consequently, for every nonempty finite type of coins
and every distribution of RSA keys whose support contains only keys with odd primes $p$ and $q$
and $|p - q| < 2 N^{1/4}$, the factoring experiment for that distribution, run with the algorithm
that outputs $F(N)$ on input $N$ and ignores its coins, outputs $1$ with probability $1$.

## Sources

- B. de Weger, *Cryptanalysis of RSA with Small Prime Difference*, Applicable Algebra in Engineering, Communication and Computing 13 (2002), 17–28, Sections 2 and 3.
