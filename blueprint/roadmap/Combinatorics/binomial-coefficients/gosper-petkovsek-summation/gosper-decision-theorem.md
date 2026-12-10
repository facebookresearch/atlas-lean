# Gosper's decision theorem for indefinite hypergeometric summation

A nonzero hypergeometric term $t(k)$ admits a hypergeometric antidifference $s(k)$ with $s(k+1) - s(k) = t(k)$ if and only if Gosper's key polynomial equation has a polynomial solution $y \in K[k]$ within Gosper's degree bound.

Let $K$ be a field of characteristic $0$ and let $t(k)$ be a nonzero hypergeometric term over $K$ with rational term ratio $r(k) = t(k + 1)/t(k) \in K(k) \setminus \{0\}$. Let $r(k) = \frac{a(k)}{b(k)}\frac{c(k + 1)}{c(k)}$ be a Gosper–Petkovšek normal form with $a, b, c \in K[k] \setminus \{0\}$ (with the nonzero scalar $Z$ absorbed into $a$) and $\gcd(a(k), b(k + h)) = 1$ for all $h \in \mathbb{N}$. Let $p(k) = a(k) + b(k - 1)$ ($l = \deg p$) and $q(k) = a(k) - b(k - 1)$ ($m = \deg q$), and define the Gosper degree bound $D(a, b, c) \in \mathbb{Z}$ by $D(a, b, c) = \deg c - m$ if $m \ge l$, and $D(a, b, c) = \max(\deg c - l + 1,\, d_0)$ if $m \le l - 1$ (where $d_0 = -2B/A$ if $-2B/A \in \mathbb{N}$ and $d_0 = -1$ otherwise, with $A = [k^l]p$ and $B = [k^{l-1}]q$).

Then the following are equivalent:

1. There exists a hypergeometric term $s(k)$ over $K$ (equivalently, a rational function $R(k) \in K(k)$ with $s(k) = R(k)\, t(k)$) such that $s(k + 1) - s(k) = t(k)$ for all sufficiently large $k$ away from poles.
2. There exists a polynomial $y \in K[k]$ with $\deg y \le D(a, b, c)$ (so no solution exists if $D(a, b, c) < 0$) satisfying Gosper's key equation

$$
a(k)\, y(k + 1) - b(k - 1)\, y(k) = c(k).
$$

When such a polynomial $y$ exists, the rational certificate $R(k) = b(k - 1)\, y(k) / c(k) \in K(k)$ yields $s(k+1) - s(k) = t(k)$ for $s(k) = R(k)\, t(k)$ at every $k \ge N_0$ with $c(k)\,c(k+1) \neq 0$, where $N_0$ is such that $t(k) \neq 0$ and $t(k + 1) = r(k)\, t(k)$ for all $k \ge N_0$, and for any integers $N_0 \le k_1 \le k_2$ such that $R$ has no poles on $\{k_1, \dots, k_2 + 1\}$ and $t$ is defined there, $\sum_{k=k_1}^{k_2} t(k) = s(k_2 + 1) - s(k_1)$. When no polynomial $y$ of degree at most $D(a, b, c)$ exists, $t(k)$ admits no hypergeometric antidifference.

## Depends on

- [Hypergeometric term over a field](hypergeometric-term-over-a-field.md)
- [Similar hypergeometric terms](similar-hypergeometric-terms.md)
- [Gosper–Petkovšek normal form of a rational function](gosper-petkovsek-normal-form.md)
- [Gosper's key polynomial equation and degree bound](gosper-key-equation-and-degree-bound.md)

## Proof depends on

- [Hypergeometric term over a field](hypergeometric-term-over-a-field.md)
- [Similar hypergeometric terms](similar-hypergeometric-terms.md)
- [Gosper–Petkovšek normal form of a rational function](gosper-petkovsek-normal-form.md)
- [Gosper's key polynomial equation and degree bound](gosper-key-equation-and-degree-bound.md)

## Sources

- R. W. Gosper, "Decision procedure for indefinite hypergeometric summation," *Proc. Natl. Acad. Sci. USA* 75 (1978), 40–42, <https://doi.org/10.1073/pnas.75.1.40>.
- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), Chapter 5 (§5.2–§5.4), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
- M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer (2011), Chapter 5 (§5.4), <https://doi.org/10.1007/978-3-7091-0445-3>.
