# Cocks–Pinch construction of pairing-friendly elliptic curves

Given any embedding degree $k \ge 1$, squarefree CM discriminant $D > 0$, and prime $r \equiv 1 \pmod{k}$ with $(-D/r) = 1$, the Cocks–Pinch algorithm constructs parameters $(p, t)$ of an ordinary elliptic curve $E/\mathbb{F}_p$ of embedding degree $k$ with $\rho = \log p / \log r \approx 2$.

Let $k \ge 1$ be a desired embedding degree, let $D > 0$ be a small squarefree integer (so that CM construction via the Hilbert class polynomial $H_{-D}$ or $H_{-4D}$ is feasible), and let $r$ be a prime such that $k \mid (r - 1)$ and $-D$ is a quadratic residue modulo $r$.

Choose a primitive $k$-th root of unity $z \in (\mathbb{Z}/r\mathbb{Z})^\times$ (so $\Phi_k(z) \equiv 0 \pmod{r}$) and a square root $s \in (\mathbb{Z}/r\mathbb{Z})^\times$ of $-D$ modulo $r$. Lift $t' \in \mathbb{Z}$ with $t' \equiv z + 1 \pmod{r}$ and $y' \in \mathbb{Z}$ with $y' \equiv (z - 1) s^{-1} \pmod{r}$. Then for any integer $j \ge 0$ setting $y = y' + j r$ such that

$$
p = \frac{(t')^2 + D y^2}{4}
$$

is an integer prime (with $p \nmid r$ and $r \nmid (p^i - 1)$ for $1 \le i < k$), there exists an ordinary elliptic curve $E/\mathbb{F}_p$ with complex multiplication by an order in $\mathbb{Q}(\sqrt{-D})$, Frobenius trace $t'$, subgroup order $r \mid \#E(\mathbb{F}_p) = p + 1 - t'$, and exact embedding degree $k$ with respect to $r$. Typically $p \approx r^2$, yielding $\rho = \log p / \log r \approx 2$.

## Depends on

- [Embedding degree](../embedding-degree-and-pairing-attacks/embedding-degree.md)

## Proof depends on

- [Embedding degree](../embedding-degree-and-pairing-attacks/embedding-degree.md)

## Expansion

Verify algebraically that $4p = (t')^2 + D y^2 \equiv (z+1)^2 - (z-1)^2 = 4z \pmod{r}$, so $p \equiv z \pmod{r}$ has exact multiplicative order $k$ modulo $r$ and $p + 1 - t' \equiv z + 1 - (z + 1) = 0 \pmod{r}$; invoke Deuring's theorem / CM curve existence for $4p = (t')^2 + D y^2$.

## Sources

- D. Freeman, M. Scott, and E. Teske, "A taxonomy of pairing-friendly elliptic curves", *Journal of Cryptology* **23** (2010), 224–280, [doi:10.1007/s00145-009-9048-z](https://doi.org/10.1007/s00145-009-9048-z), Theorem 4.1 (Algorithm 4.1).
