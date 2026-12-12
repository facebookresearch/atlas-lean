# Gosper–Petkovšek normal form of a rational function

Every nonzero rational function $r \in K(k)$ over a field $K$ of characteristic $0$ factors as $r(k) = Z\, \frac{a(k)}{b(k)}\, \frac{c(k+1)}{c(k)}$ where $a, b, c \in K[k]$ are monic and $(a, b)$ has dispersion $-\infty$.

Let $K$ be a field of characteristic $0$ and let $r \in K(k) \setminus \{0\}$. Then there exist a nonzero scalar $Z \in K^\times$ and monic polynomials $a, b, c \in K[k]$ such that

$$
r(k) = Z\, \frac{a(k)}{b(k)}\, \frac{c(k + 1)}{c(k)}
$$

and the following three coprimality conditions hold:

1. $\gcd(a(k),\, b(k + h)) = 1$ for every nonnegative integer $h \in \mathbb{N}$ (that is, $\operatorname{disp}(a, b) = -\infty$);
2. $\gcd(a(k),\, c(k)) = 1$;
3. $\gcd(b(k),\, c(k + 1)) = 1$.

Writing $r(k) = Z\, f(k)/g(k)$ with monic coprime $f, g \in K[k]$, the triple $(a, b, c)$ is constructed algorithmically in finitely many steps by computing the nonnegative integer roots $h_1 < h_2 < \dots < h_m$ of $\operatorname{Res}_k(f(k), g(k + h)) = 0$ and iteratively transferring each factor $d(k) = \gcd(f(k), g(k + h_i))$ from $f(k)$ and $g(k)$ into $c(k) \mapsto c(k) \prod_{j=1}^{h_i} d(k - j)$. Condition 1 alone gives a Gosper form; all three conditions together give the strict Gosper–Petkovšek normal form, in which $Z$ is uniquely determined.

## Depends on

- [Dispersion of two polynomials](polynomial-dispersion.md)

## Proof depends on

- [Dispersion of two polynomials](polynomial-dispersion.md)

## Sources

- R. W. Gosper, "Decision procedure for indefinite hypergeometric summation," *Proc. Natl. Acad. Sci. USA* 75 (1978), 40–42, <https://doi.org/10.1073/pnas.75.1.40>.
- M. Petkovšek, "Hypergeometric solutions of linear recurrences with polynomial coefficients," *J. Symbolic Comput.* 14 (1992), 243–264 (Theorem 2.1 and Algorithm 2.1), <https://doi.org/10.1016/0747-7171(92)90038-6>.
- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), Chapter 5 (§5.3, Theorem 5.3.1), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
