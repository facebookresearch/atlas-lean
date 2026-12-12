# Barreto–Lynn–Scott (BLS) families of pairing-friendly curves

Barreto–Lynn–Scott (BLS) curves are parameterized polynomial families of ordinary $j = 0$ (CM discriminant $-3$) elliptic curves with embedding degrees $k$ divisible by $3$ (such as BLS12 and BLS24), supporting high security levels and efficient sextic twists.

For an embedding degree $k$ with $3 \mid k$ and $k \not\equiv 0 \pmod{18}$ (most prominently $k = 12$ and $k = 24$), the **Barreto–Lynn–Scott (BLS) family** sets $t(u) = u + 1$ and $r(u) = \Phi_k(u)$ (or a small rational fraction of $\Phi_k(u)$), and defines the base-field prime polynomial $p(u) \in \mathbb{Q}[u]$ by solving the $D = 3$ CM equation $4p(u) - t(u)^2 = 3 y(u)^2$ with $y(u) \equiv (t(u) - 2)/\sqrt{-3} \pmod{\Phi_k(u)}$.

For $k = 12$ (**BLS12**, including BLS12-381), the explicit polynomials are

$$
t(u) = u + 1, \qquad r(u) = \Phi_{12}(u) = u^4 - u^2 + 1,
$$

$$
p(u) = \frac{1}{3}(u - 1)^2 (u^4 - u^2 + 1) + u,
$$

with $\rho = \deg p / \deg r = 3/2$ and $p(u) \in \mathbb{Z}$ whenever $u \equiv 1 \pmod{3}$. For $k = 24$ (**BLS24**), $r(u) = u^8 - u^4 + 1$ and $p(u) = \frac{1}{3}(u - 1)^2 (u^8 - u^4 + 1) + u$ has $\rho = 5/4$. Whenever $p(u)$ is prime and $r(u)$ has a large prime factor $r$ (or is prime), an elliptic curve $E/\mathbb{F}_{p(u)} : y^2 = x^3 + b$ of order $p(u) + 1 - t(u)$ has embedding degree $k$ and admits a sextic twist over $\mathbb{F}_{p^{k/6}}$.

## Depends on

- [Barreto–Naehrig (BN) family of pairing-friendly elliptic curves](barreto-naehrig-curves.md)
- [Embedding degree](../embedding-degree-and-pairing-attacks/embedding-degree.md)

## Proof depends on

None.

## Sources

- P. S. L. M. Barreto, B. Lynn, and M. Scott, "Constructing elliptic curves with prescribed embedding degrees", in *SCN 2002*, Lecture Notes in Computer Science 2576, Springer, 2003, pp. 257–267, [doi:10.1007/3-540-36413-7_19](https://doi.org/10.1007/3-540-36413-7_19).
- C. Costello, K. Lauter, and M. Naehrig, "Attractive subfamilies of BLS curves for implementing high-security pairings", in *INDOCRYPT 2011*, Lecture Notes in Computer Science 7107, Springer, 2011, pp. 320–342, [doi:10.1007/978-3-642-25578-6_23](https://doi.org/10.1007/978-3-642-25578-6_23).
