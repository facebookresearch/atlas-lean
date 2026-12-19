# Barreto–Naehrig (BN) family of pairing-friendly elliptic curves

Barreto–Naehrig (BN) curves form a complete polynomial family of ordinary prime-order elliptic curves $E/\mathbb{F}_{p(x)}: y^2 = x^3 + b$ of CM discriminant $-3$, embedding degree $k = 12$, and optimal $\rho$-value $\rho = 1$.

Define the integer polynomials in a parameter $u \in \mathbb{Z}$:

$$
p(u) = 36u^4 + 36u^3 + 24u^2 + 6u + 1,
$$

$$
t(u) = 6u^2 + 1, \qquad r(u) = p(u) + 1 - t(u) = 36u^4 + 36u^3 + 18u^2 + 6u + 1.
$$

A **Barreto–Naehrig (BN) curve** is an elliptic curve of the form $E/\mathbb{F}_p : y^2 = x^3 + b$ ($b \in \mathbb{F}_p^\times$) where $p = p(u)$ and $r = r(u)$ are both prime for an integer $u \in \mathbb{Z} \setminus \{0\}$, and $b$ is chosen so that $\#E(\mathbb{F}_p) = r$.

These polynomials satisfy the polynomial CM equation $4p(u) - t(u)^2 = 3(6u^2 + 4u + 1)^2$ (CM discriminant $D = 3$, $j$-invariant $0$, admitting a sextic twist over $\mathbb{F}_{p^2}$) and the cyclotomic divisibility $\Phi_{12}(t(u) - 1) \equiv 0 \pmod{r(u)}$. Consequently, every BN curve has prime order $r = \#E(\mathbb{F}_p)$ (cofactor $1$, $\rho = \log p / \log r = 1$) and exact embedding degree $k = 12$.

## Depends on

- [Embedding degree](../embedding-degree-and-pairing-attacks/embedding-degree.md)
- [Cocks–Pinch construction of pairing-friendly elliptic curves](cocks-pinch-pairing-friendly-curves.md)

## Proof depends on

None.

## Sources

- P. S. L. M. Barreto and M. Naehrig, "Pairing-friendly elliptic curves of prime order", in *SAC 2005*, Lecture Notes in Computer Science 3897, Springer, 2006, pp. 319–331, [doi:10.1007/11693383_22](https://doi.org/10.1007/11693383_22), Section 3.
- D. Freeman, M. Scott, and E. Teske, "A taxonomy of pairing-friendly elliptic curves", *Journal of Cryptology* **23** (2010), 224–280, [doi:10.1007/s00145-009-9048-z](https://doi.org/10.1007/s00145-009-9048-z), Section 6.6.
