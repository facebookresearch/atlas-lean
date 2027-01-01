# Eigenfunctions indexed by fractions modulo one

For an integer $b\ge 2$, give $X=\{0,\ldots,b-1\}^{\mathbb N}$ the product topology of discrete digits, indexed from zero. Let $T$ add one with carry from digit zero towards higher indices, sending the all-maximal sequence to zero. Put $N_n(x)=\sum_{0\le i<n}x_i b^i$ for $n\ge 0$.

Write $e(t)=\exp(2\pi i t)$. For a class $r\in\mathbb Z[1/b]/\mathbb Z$, choose integers $m$ and $n\ge 0$ with $r=m/b^n\pmod{1}$, allowing $m$ to have either sign. Then

$$
\varphi_r(x)=e\left(\frac{mN_n(x)}{b^n}\right)
$$

is independent of the choice of representative and denominator. It satisfies $\varphi_r(Tx)=e(r)\varphi_r(x)$ for every $x\in X$, where $e(r)$ uses any representative of $r$.

## Depends on

- [Adding one on digit prefixes](adding-one-on-digit-prefixes.md)

## Expansion

Compare two representatives at a common power of the base. Check the carry convention against E.12.

## Sources

F. Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*, M2 lecture notes, Université Paris-Saclay, 2026–27, E.12, p. 65, for the digit convention.

The result is derived here.
