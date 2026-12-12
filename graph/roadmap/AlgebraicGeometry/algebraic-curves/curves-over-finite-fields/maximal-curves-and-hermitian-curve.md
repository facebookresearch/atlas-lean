# Maximal curves over finite fields and the Hermitian curve

A smooth, projective, geometrically irreducible curve $C$ of genus $g$ over $\mathbb{F}_{q^2}$ is maximal if $\#C(\mathbb{F}_{q^2}) = q^2 + 1 + 2gq$; the canonical example is the Hermitian curve $y^q + y = x^{q+1}$.

Let $q$ be a prime power. A smooth, projective, geometrically irreducible curve $C$ of genus $g \ge 0$ over $\mathbb{F}_{q^2}$ is called **$\mathbb{F}_{q^2}$-maximal** if it attains the Hasse–Weil upper bound:

$$
\#C(\mathbb{F}_{q^2}) = q^2 + 1 + 2gq.
$$

Equivalently, its $L$-polynomial over $\mathbb{F}_{q^2}$ is $L(C/\mathbb{F}_{q^2}, T) = (1 + qT)^{2g}$. By Ihara's genus bound, every $\mathbb{F}_{q^2}$-maximal curve satisfies

$$
g \le \frac{q(q - 1)}{2}.
$$

The **Hermitian curve** $\mathcal{H}_q$ over $\mathbb{F}_{q^2}$ is the smooth plane projective curve of degree $q + 1$ defined by the homogeneous equation

$$
Y^q Z + Y Z^q = X^{q+1}
$$

(affine model $y^q + y = x^{q+1}$). It has genus $g(\mathcal{H}_q) = q(q-1)/2$ and $\#\mathcal{H}_q(\mathbb{F}_{q^2}) = q^3 + 1 = q^2 + 1 + 2g(\mathcal{H}_q)q$, uniquely attaining the maximal genus among all $\mathbb{F}_{q^2}$-maximal curves up to $\mathbb{F}_{q^2}$-isomorphism (Rück–Stichtenoth theorem).

## Depends on

- [Hasse–Weil bound for curves over finite fields](hasse-weil-bound-for-curves.md)

## Proof depends on

None.

## Sources

- H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Springer, 2009, [doi:10.1007/978-3-540-76878-4](https://doi.org/10.1007/978-3-540-76878-4), Section 6.4 (Lemma 6.4.4) and Section 5.3.
- H.-G. Rück and H. Stichtenoth, "A characterization of Hermitian function fields over finite fields", *Journal für die reine und angewandte Mathematik* **457** (1994), 185–188, [doi:10.1515/crll.1994.457.185](https://doi.org/10.1515/crll.1994.457.185).
