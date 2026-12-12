# q-Gosper decision theorem for indefinite q-hypergeometric summation

When $q$ is not a root of unity, a nonzero $q$-hypergeometric term $t(k)$ admits a $q$-hypergeometric antidifference $s(k)$ with $s(k+1) - s(k) = t(k)$ if and only if the $q$-Gosper key polynomial equation admits a Laurent polynomial solution within explicit degree bounds.

Let $K$ be a field of characteristic $0$, let $q$ be an indeterminate over $K$ (or a nonzero scalar in $K$ not a root of unity), and let $t(k)$ be a nonzero $q$-hypergeometric term with consecutive ratio $t(k + 1)/t(k) = r(q^k)$, where $r(x) = \frac{a(x)}{b(x)} \frac{c(q x)}{c(x)} \in K(q)(x)$ is written in $q$-Gosper–Petkovšek normal form with $a, b, c \in K(q)[x] \setminus \{0\}$ (absorbing any power $Z x^m$ into $a(x)$ or $b(x)$, so that $\gcd(a(x), b(q^h x)) = 1$ for all $h \in \mathbb{N}$).

Then the following are equivalent:

1. There exists a $q$-hypergeometric term $s(k)$ with $s(k)/t(k) = R(q^k) \in K(q)(q^k)$ satisfying $s(k + 1) - s(k) = t(k)$ for all sufficiently large $k$ away from poles.
2. There exists a Laurent polynomial $y(x) \in K(q)[x, x^{-1}]$ solving the **$q$-Gosper key equation**

$$
a(x)\, y(q x) - b(q^{-1} x)\, y(x) = c(x),
$$

with $\deg y$ bounded above by $\max(\deg c - \deg a,\, d_0)$, where $d_0 \in \mathbb{N}$ is the unique nonnegative integer (if any) satisfying $\operatorname{lc}(a)\, q^{d_0} = \operatorname{lc}(b)\, q^{-\deg b}$ when $\deg a = \deg b$ (and $d_0 = -1$ otherwise), and with $x^{\beta_0} y(x) \in K(q)[x]$, where $\beta_0$ is the positive integer with $a(0) = q^{\beta_0}\, b(0)$ if there is one and $\beta_0 = 0$ otherwise.

When such $y$ exists, $s(k) = \frac{b(q^{k-1})\, y(q^k)}{c(q^k)}\, t(k)$ certifies $s(k + 1) - s(k) = t(k)$ at every $k \ge N_0$ with $c(q^k)\,c(q^{k+1}) \neq 0$, where $N_0$ is such that $t(k) \neq 0$ and $t(k + 1) = r(q^k)\, t(k)$ for all $k \ge N_0$.

## Depends on

- [Basic (q-) hypergeometric and q-proper terms](q-hypergeometric-term.md)
- [q-Gosper–Petkovšek normal form of a rational function](q-gosper-petkovsek-normal-form.md)
- [Gosper's decision theorem for indefinite hypergeometric summation](../gosper-petkovsek-summation/gosper-decision-theorem.md)

## Proof depends on

- [Basic (q-) hypergeometric and q-proper terms](q-hypergeometric-term.md)
- [q-Gosper–Petkovšek normal form of a rational function](q-gosper-petkovsek-normal-form.md)
- [Gosper's decision theorem for indefinite hypergeometric summation](../gosper-petkovsek-summation/gosper-decision-theorem.md)

## Sources

- T. H. Koornwinder, "On Zeilberger's algorithm and its $q$-analogue," *J. Comput. Appl. Math.* 48 (1993), 91–111 (Theorem 2.2), <https://doi.org/10.1016/0377-0427(93)90317-5>.
- P. Paule and A. Riese, "A Mathematica $q$-analogue of Zeilberger's algorithm based on an algebraically motivated approach to $q$-hypergeometric telescoping," *Fields Inst. Commun.* 14, AMS (1997), 179–210 (§2), <https://doi.org/10.1090/fic/014/12>.
