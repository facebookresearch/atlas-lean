# Weil zeta function and L-polynomial of a curve over a finite field

For a smooth, projective, geometrically irreducible curve $C$ of genus $g \ge 0$ over a finite field $\mathbb{F}_q$, the Weil zeta function $Z(C/\mathbb{F}_q, T)$ encodes the point counts $N_r = \#C(\mathbb{F}_{q^r})$ for all $r \ge 1$.

Let $\mathbb{F}_q$ be a finite field of cardinality $q = p^a$ and let $C$ be a smooth, projective, geometrically irreducible algebraic curve of genus $g \ge 0$ over $\mathbb{F}_q$. For each integer $r \ge 1$, let $N_r = \#C(\mathbb{F}_{q^r})$ denote the number of $\mathbb{F}_{q^r}$-rational points of $C$.

The **Weil zeta function** of $C$ over $\mathbb{F}_q$ is the formal power series in $\mathbb{Q}[[T]]$, convergent on $|T| < q^{-1}$, defined by

$$
Z(C/\mathbb{F}_q, T) = \exp\left(\sum_{r=1}^{\infty} \frac{N_r}{r} T^r\right) = \prod_{P \in |C|} \left(1 - T^{\deg P}\right)^{-1},
$$

where $|C|$ is the set of closed points of $C$ and $\deg P = [\kappa(P):\mathbb{F}_q]$. By the rationality theorem of F. K. Schmidt and Weil, there exists a unique polynomial $L(C/\mathbb{F}_q, T) \in \mathbb{Z}[T]$ of degree $2g$ with $L(0) = 1$, called the **$L$-polynomial** of $C$, such that

$$
Z(C/\mathbb{F}_q, T) = \frac{L(C/\mathbb{F}_q, T)}{(1 - T)(1 - qT)}.
$$

When $g = 0$ (e.g. $C = \mathbb{P}^1$), $L(C/\mathbb{F}_q, T) = 1$ and $N_r = q^r + 1$ for all $r \ge 1$.

## Depends on

- [Genus of a smooth proper curve](../jacobians-of-curves/genus.md)

## Proof depends on

None.

## Sources

- H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics 254, Springer, 2009, [doi:10.1007/978-3-540-76878-4](https://doi.org/10.1007/978-3-540-76878-4), Chapter 5, Definition 5.1.1 and Theorem 5.1.15.
