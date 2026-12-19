# Random prime generation with the Miller–Rabin test

Fix $n_0 \ge 3$ and assume that for every $m \ge n_0$ at least a $1/(3m)$ fraction of the [$m$-bit integers](bit-interval.md) are prime. The [prime generator](generate.md) that, on input $1^n$, draws up to $3n^2$ independent uniform odd $n$-bit [candidates](candidate.md), runs the [Miller–Rabin test](../../../../algebraic-and-numerical-algorithms/miller-rabin-primality-test/miller-rabin.md) with $n$ independent uniform [bases](bases.md) in $\{1, \dots, p - 1\}$ on each, and returns the first candidate that passes, satisfies, for every $n \ge n_0$:

1. it returns a composite number with probability at most $3n^2\,4^{-n} \le 3n^2\,2^{-n}$;
2. it fails to return any number with probability at most $e^{-n}$;
3. every run uses at most $12n^4$ unit operations, and its [schoolbook bit-work charge](schoolbook-charge.md) is at most $15(n+1)^6$, so its cost is polynomial in the input length in this cost model, in which uniform sampling is a primitive;
4. every returned number is an odd $n$-bit integer.

For every $n \ge n_0$ and [RSA factors](rsa-factors.md) drawn by two independent runs, a composite factor has probability at most $6n^2\,4^{-n}$, missing output at most $2e^{-n}$, and equal factors at most $9n^4/2^{n-2}$; the factors fail to be those of an [RSA key](../../rsa-cryptosystem/key.md) with modulus $pq$ with probability at most $6n^2\,4^{-n} + 9n^4/2^{n-2}$; distinct prime factors give an RSA key with modulus $pq$ for any exponents $e, d$ with $ed \equiv 1 \pmod{\varphi(pq)}$; the two runs use at most $24n^4 + 1$ unit operations with schoolbook charge at most $31(n+1)^6$; and the [RSA modulus](rsa-modulus.md) is missing with probability at most $2e^{-n}$.

## Sources

- J. Katz and Y. Lindell, "Introduction to Modern Cryptography", 3rd edition, CRC Press, 2020.
- D. E. Knuth, "The Art of Computer Programming, Volume 2: Seminumerical Algorithms", 3rd edition, Addison-Wesley, 1997.

The prime density is a hypothesis here, and the operation counts and schoolbook charges, in the cost model stated here, and the bound on equal factors are derived here.
