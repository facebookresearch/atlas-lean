# Generic sequences of small algebraic points

A sequence $(x_n)_{n \ge 1}$ of algebraic points on an irreducible projective variety $X/K$ is generic if no proper closed subvariety contains infinitely many terms, and small with respect to $\overline{L}$ if $h_{\overline{L}}(x_n)$ converges to the normalized height $h_{\overline{L}}(X)/((d+1)\deg_L(X))$.

**Definition (Generic sequence and small sequence of points).** Let $K$ be a number field, let $X$ be an irreducible projective variety over $K$ of dimension $d \ge 1$ with a proper flat integral model $\mathcal{X}/\mathcal{O}_K$, and let $\overline{L}$ be an integrable semipositive adelic (or Hermitian) line bundle on $X$ with ample generic fiber $L_K$ (so $\deg_L(X) > 0$). Let $(x_n)_{n \ge 1}$ be a sequence of closed points in $X(\overline{K})$.

1. The sequence $(x_n)$ is **generic** if for every proper closed $K$-subvariety $Z \subsetneq X$, the set $\{n \ge 1 : x_n \in Z(\overline{K})\}$ is finite.
2. Following Yuan (2008, §1.2), the sequence $(x_n)$ is **small** with respect to $\overline{L}$ if

$$
\lim_{n \to \infty} h_{\overline{L}}(x_n) = \frac{h_{\overline{L}}(X)}{(d + 1)\,\deg_L(X)}.
$$

## Depends on

- [Essential minimum and absolute minimum of a subvariety](../neron-tate-heights-and-faltings-theory/essential-minimum-of-a-subvariety.md)
- [Zhang's theorem on successive minima](../neron-tate-heights-and-faltings-theory/zhang-theorem-on-successive-minima.md)

## Proof depends on

- [Essential minimum and absolute minimum of a subvariety](../neron-tate-heights-and-faltings-theory/essential-minimum-of-a-subvariety.md)
- [Zhang's theorem on successive minima](../neron-tate-heights-and-faltings-theory/zhang-theorem-on-successive-minima.md)

## Sources

- Xinyi Yuan, *Big line bundles over arithmetic varieties*, Inventiones Mathematicae 173 (2008), no. 3, 603–649, §1.2, <https://doi.org/10.1007/s00222-008-0127-9>.
- Lucien Szpiro, Emmanuel Ullmo, and Shou-Wu Zhang, *Équirépartition des petits points*, Inventiones Mathematicae 127 (1997), no. 2, 337–347, §1, <https://doi.org/10.1007/s002220050123>.
- Shou-Wu Zhang, *Equidistribution of small points on abelian varieties*, Annals of Mathematics (2) 147 (1998), no. 1, 159–165, §1, <https://doi.org/10.2307/120986>.
