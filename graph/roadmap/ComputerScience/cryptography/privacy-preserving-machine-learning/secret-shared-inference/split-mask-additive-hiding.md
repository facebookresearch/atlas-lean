# Statistical distance bound for the ideal split truncation mask

Let $n,t,k,m,\kappa$ be integers with $n\ge 1$, $0\le t\le n$, $0<m<k$, and $\kappa\ge 0$. Put $N=\binom{n}{t}$, $\nu=\lceil\log_2 N\rceil$, and $\ell=\kappa+k-m$. Take $S$ from the ideal sum-of-uniforms law with parameters $n,t,\ell$, and independently of its entire summand vector take $L$ uniform on $\{0,\ldots,2^m-1\}$. Set $R=2^mS+L$. For a prime $q>2^{k+\kappa+\nu+1}$ and any fixed integer $x\in\{0,\ldots,2^k-1\}$, write $C=(x+R)\bmod q$ for the least nonnegative residue. Then

$$
\frac12\sum_{c=0}^{q-1}\bigl|\Pr(C=c)-\Pr(R=c)\bigr|<2^{-\kappa}.
$$

## Depends on

- [Ideal sum-of-uniforms output law of PRandInt](prandint-ideal-sum-law.md)

## Proof depends on

- [Statistical distance bound for a bounded uniform mask](bounded-uniform-additive-masking.md)

## Sources

- Octavian Catrina and Amitabh Saxena, "Secure Computation with Fixed-Point Numbers", Financial Cryptography and Data Security (2010), LNCS 6052, DOI 10.1007/978-3-642-14577-3_6, §2.3, “Shared random values,” mask distribution (2), and §3.1, Protocol 3.1, steps 2–7 and “Security.”
