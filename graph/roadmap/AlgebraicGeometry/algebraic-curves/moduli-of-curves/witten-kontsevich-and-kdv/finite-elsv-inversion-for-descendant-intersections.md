# Finite ELSV inversion for descendant intersections

**Theorem (Kazarian–Lando, §2.2, Theorem 2.1).** Let $g\ge 0$ and $n\ge 1$ satisfy $2g-2+n>0$. Let $d_1,\ldots,d_n$ be nonnegative integers with $\sum_i d_i=3g-3+n$. Write $h_{g;b_1,\ldots,b_n}$ for the weighted count of connected genus-$g$ ramified covers of $\mathbb P^1$ with fixed branch points, labelled preimages of positive local degrees $b_1,\ldots,b_n$ over one distinguished target point, and only simple ramification elsewhere. Each cover is weighted by the reciprocal of the order of its automorphism group. For each summand put $m=2g-2+n+\sum_i b_i$, the number of simple branch points. Then the descendant intersection number on $\overline{\mathcal M}_{g,n}$ is

$$
\left\langle \tau_{d_1}\cdots\tau_{d_n}\right\rangle_g
=\sum_{b_1=1}^{d_1+1}\cdots\sum_{b_n=1}^{d_n+1}
\frac{h_{g;b_1,\ldots,b_n}}{m!}
\prod_{i=1}^n\frac{(-1)^{d_i+1-b_i}}{(d_i+1-b_i)!\,b_i^{b_i-1}}.
$$

## Proof

For $d\ge 0$ and $1\le b\le d+1$, set $c_{db}=(-1)^{d+1-b}/((d+1-b)!(b-1)!)$. The coefficient of $x^a$ in $\sum_b c_{db}/(1-bx)$ is $\sum_b c_{db}b^a$. For $0\le a\le d$ this sum is $(-1)^d/d!$ times the value at $z=1$ of $(z\,d/dz)^a[z(1-z)^d]$. It is zero for $a<d$ and one for $a=d$. This is the cancellation in Kazarian–Lando, §2.2, Eq. (6).

Normalize the ELSV formula by dividing by $m!\prod_i b_i^{b_i}/b_i!$. In the resulting integral, sum the factors $(1-b_i\psi_i)^{-1}$ with weights $c_{d_i b_i}$. The product of the resulting series starts with $\prod_i\psi_i^{d_i}$, already in top degree. The degree-zero term of the dual Hodge Chern class is $1$, so only this product survives integration. Substituting the normalizing factors gives the displayed sum (Kazarian–Lando, §2.1, Eqs. (3)–(4), and §2.2, Theorem 2.1).

## Depends on

- [Descendant $\psi$-class intersection numbers $\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g$](descendant-intersection-numbers.md)

## Sources

- M. E. Kazarian and S. K. Lando, *An algebro-geometric proof of Witten's conjecture*, J. Amer. Math. Soc. 20 (2007), 1079–1089, [doi:10.1090/S0894-0347-07-00566-8](https://doi.org/10.1090/S0894-0347-07-00566-8); [arXiv:math/0601760v1](https://arxiv.org/pdf/math/0601760v1), §2.1, Eqs. (3)–(4), and §2.2, Eq. (6) and Theorem 2.1 (pp. 3–5).
