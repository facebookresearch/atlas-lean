# q-Gosper–Petkovšek normal form of a rational function

For $q$ not a root of unity, every nonzero rational function $r(x) \in K(q)(x)$ admits a $q$-Gosper–Petkovšek normal form $r(x) = Z x^m \frac{a(x)}{b(x)} \frac{c(qx)}{c(x)}$ with $\gcd(a(x), b(q^h x)) = 1$ for all $h \in \mathbb{N}$.

Let $K$ be a field of characteristic $0$, let $q$ be an indeterminate over $K$ (or a nonzero scalar in $K$ that is not a root of unity), and let $r(x) \in K(q)(x) \setminus \{0\}$. Then there exist a nonzero scalar $Z \in K(q)^\times$, an integer $m \in \mathbb{Z}$, and monic polynomials $a, b, c \in K(q)[x]$ with $a(0) \neq 0$, $b(0) \neq 0$, $c(0) \neq 0$ such that

$$
r(x) = Z\, x^m\, \frac{a(x)}{b(x)}\, \frac{c(q x)}{c(x)}
$$

and the following coprimality conditions hold:

1. $\gcd(a(x),\, b(q^h x)) = 1$ for every nonnegative integer $h \in \mathbb{N}$ (equivalently, the $q$-dispersion $\operatorname{qdisp}(a, b) = \sup\{h \in \mathbb{N} : \deg \gcd(a(x), b(q^h x)) \ge 1\}$ equals $-\infty$);
2. $\gcd(a(x),\, c(x)) = 1$;
3. $\gcd(b(x),\, c(q x)) = 1$.

Because $q$ is not a root of unity, the resultant $\operatorname{Res}_x(f(x), g(y x))$ has only finitely many roots of the form $y = q^h$ ($h \in \mathbb{N}$), so iterative extraction of $d(x) = \gcd(f(x), g(q^h x))$ into $c(x)$ terminates in finitely many steps. The hypothesis that $q$ is not a root of unity is essential: if $q^N = 1$, shifting by $q^N$ fixes $b$ and $q$-dispersion can fail to be finite.

## Depends on

- [Basic (q-) hypergeometric and q-proper terms](q-hypergeometric-term.md)
- [Gosper–Petkovšek normal form of a rational function](../gosper-petkovsek-summation/gosper-petkovsek-normal-form.md)

## Proof depends on

- [Basic (q-) hypergeometric and q-proper terms](q-hypergeometric-term.md)
- [Gosper–Petkovšek normal form of a rational function](../gosper-petkovsek-summation/gosper-petkovsek-normal-form.md)

## Sources

- T. H. Koornwinder, "On Zeilberger's algorithm and its $q$-analogue," *J. Comput. Appl. Math.* 48 (1993), 91–111 (Lemma 2.1), <https://doi.org/10.1016/0377-0427(93)90317-5>.
- P. Paule and A. Riese, "A Mathematica $q$-analogue of Zeilberger's algorithm based on an algebraically motivated approach to $q$-hypergeometric telescoping," *Fields Inst. Commun.* 14, AMS (1997), 179–210 (§2), <https://doi.org/10.1090/fic/014/12>.
