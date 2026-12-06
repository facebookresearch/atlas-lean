# An oracle for the RSA half predicate inverts RSA

For natural numbers $N$, $x$ and $r$,
let $P_x(r) = [\,xr \bmod N > N/2\,]$ be the bit that is $1$ exactly when $2\,(xr \bmod N) > N$.
For a natural number $m$ and bits $b_0, \dots, b_{m-1}$, let $c = \sum_{k\lt m} b_k 2^{m-1-k}$ and
$D_{N,m}(b_0, \dots, b_{m-1}) = \lfloor (cN + 2^m - 1)/2^m \rfloor$, which is
$\lceil cN/2^m \rceil$.

1. If $N$ is odd, $N \le 2^m$ and $x < N$, then $D_{N,m}(P_x(2^0), \dots, P_x(2^{m-1})) = x$,
   and every $x' < N$ with $P_{x'}(2^k) = P_x(2^k)$ for all $k < m$ equals $x$.
2. If $N > 0$ is even, then $0 < N/2 < N$ and $P_{N/2}(r) = P_0(r)$ for every $r$.
3. Let $(p, q, e, d)$ be an RSA key whose modulus $n = pq$ is odd, let $n \le 2^m$, and let $O$
   map $\mathbb{Z}/n\mathbb{Z}$ to bits so that $O(w^e) = [\,w > n/2\,]$ for every
   $w \in \mathbb{Z}/n\mathbb{Z}$, where $w$ is read as an integer in $[0, n)$. For
   $y \in \mathbb{Z}/n\mathbb{Z}$, let $I(y)$ be the residue modulo $n$ of
   $D_{n,m}(O(2^{0 \cdot e} y), \dots, O(2^{(m-1)e} y))$, computed from the answers of $O$ at
   $2^{ke} y$ for $k < m$. Then for every $x \in \mathbb{Z}/n\mathbb{Z}$, $2^{ke} x^e = (2^k x)^e$
   for every $k$, and $I(x^e) = x$.
4. Let $(p, q, e, d)$ be an RSA key whose modulus $n$ is odd, and let $O$ map
   $\mathbb{Z}/n\mathbb{Z}$ to bits. If $O(w^e)$ is the least significant bit of $w$ for every
   $w \in \mathbb{Z}/n\mathbb{Z}$, read as an integer in $[0, n)$, then $O(2^e w^e) = [\,w > n/2\,]$
   for every $w$. If $O(w^e) = [\,w > n/2\,]$ for every $w$, then $O((2^{-1})^e w^e)$ is the least
   significant bit of $w$ for every $w$, where $2^{-1}$ is the inverse of $2$ modulo $n$.
5. Let a distribution on RSA keys give positive probability only to keys with odd moduli, and let
   $O$ assign to every public key $(n, e)$ a map from $\mathbb{Z}/n\mathbb{Z}$ to bits. Consider the
   adversary that, on the public key $(n, e)$ and the challenge $y$, whatever its coins, outputs
   $I(y)$ as in 3, formed from the map that $O$ assigns to $(n, e)$ and with $m$ the bit length of
   $n$, so that $n < 2^m$. If $O(w^e) = [\,w > n/2\,]$ for every key of positive probability and
   every $w$, this adversary wins the RSA-inversion experiment with probability $1$. If $O(w^e)$ is
   the least significant bit of $w$ for every key of positive probability and every $w$, the same
   adversary run with $c \mapsto O(2^e c)$ in place of $O$ wins it with probability $1$.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023, Exercise 12.21; W. Alexi, B. Chor, O. Goldreich and C. P. Schnorr, *RSA and Rabin Functions: Certain Parts Are as Hard as the Whole*, SIAM Journal on Computing 17(2) (1988), 194–209, Theorem 1 and the Corollary to Theorem 1 in Section 5.
