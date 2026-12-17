# Statistical distance bound for a bounded uniform mask

Let $k\ge 1$ and $\kappa\ge 0$ be integers, let $q>2^{k+\kappa+1}$ be prime, and fix an integer $x\in\{0,\ldots,2^k-1\}$. Let $U$ be uniform on $\{0,\ldots,2^{k+\kappa}-1\}$ and set $Y=(x+U)\bmod q$, taking the least nonnegative residue. The statistical distance between $Y$ and $U$ satisfies

$$
\frac12\sum_{c=0}^{q-1}\bigl|\Pr(Y=c)-\Pr(U=c)\bigr|<2^{-\kappa}.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- Octavian Catrina and Amitabh Saxena, "Secure Computation with Fixed-Point Numbers", Financial Cryptography and Data Security (2010), LNCS 6052, DOI 10.1007/978-3-642-14577-3_6, §2.1, statistical distance, and §2.3, “Shared random values,” bounded uniform mask.
