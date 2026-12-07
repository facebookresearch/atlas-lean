# Gosper's key polynomial equation and degree bound

In Gosper's algorithm, every rational solution $y \in K(k)$ of the key equation $a(k) y(k+1) - b(k-1) y(k) = c(k)$ is necessarily a polynomial in $K[k]$ whose degree satisfies an explicit computable upper bound.

Let $K$ be a field of characteristic $0$ and let $a, b, c \in K[k]$ be nonzero polynomials satisfying $\gcd(a(k), b(k + h)) = 1$ for every $h \in \mathbb{N}$ (as in a Gosper–Petkovšek normal form $Z a(k) c(k+1) / (b(k) c(k))$ with the constant $Z$ absorbed into $a$). Suppose $y \in K(k)$ satisfies **Gosper's key equation**

$$
a(k)\, y(k + 1) - b(k - 1)\, y(k) = c(k).
$$

Then:

1. **Polynomiality:** $y \in K[k]$ has no nontrivial denominator. If $y = u/v$ with coprime $u, v \in K[k]$ and $\deg v \ge 1$, then setting $h = \operatorname{disp}(v, v) \ge 0$ forces a nonconstant factor of $v(k)$ to divide $b(k - 1)$ and a nonconstant factor of $v(k + 1)$ to divide $a(k)$, producing a common factor of $a(k)$ and $b(k + h)$ and contradicting $\gcd(a(k), b(k + h)) = 1$.
2. **Degree bound (non-degenerate leading terms):** Define $p(k) = a(k) + b(k - 1)$ and $q(k) = a(k) - b(k - 1)$, with $l = \deg p$ and $m = \deg q$ (taking $\deg 0 = -\infty$). If $m \ge l$ (in particular if $\deg a \neq \deg b$ or $\operatorname{lc}(a) \neq \operatorname{lc}(b)$), then any nonzero polynomial solution satisfies $\deg y = \deg c - m$ (so no solution exists if $\deg c < m$).
3. **Degree bound (cancellation case):** If $m \le l - 1$, let $A$ be the coefficient of $k^l$ in $p(k)$ (so $A = 2\operatorname{lc}(a) \neq 0$) and $B$ the coefficient of $k^{l-1}$ in $q(k)$ (with $B = 0$ if $m < l - 1$). Then every nonzero polynomial solution satisfies $\deg y \le \max(\deg c - l + 1,\, d_0)$, where $d_0 = -2B/A$ if $-2B/A \in \mathbb{N}$ and $d_0 = -1$ otherwise.

## Depends on

- [Dispersion of two polynomials](polynomial-dispersion.md)
- [Gosper–Petkovšek normal form of a rational function](gosper-petkovsek-normal-form.md)

## Proof depends on

- [Dispersion of two polynomials](polynomial-dispersion.md)
- [Gosper–Petkovšek normal form of a rational function](gosper-petkovsek-normal-form.md)

## Sources

- R. W. Gosper, "Decision procedure for indefinite hypergeometric summation," *Proc. Natl. Acad. Sci. USA* 75 (1978), 40–42, <https://doi.org/10.1073/pnas.75.1.40>.
- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), Chapter 5 (§5.2–§5.4), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
- M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer (2011), Chapter 5 (§5.4), <https://doi.org/10.1007/978-3-7091-0445-3>.
