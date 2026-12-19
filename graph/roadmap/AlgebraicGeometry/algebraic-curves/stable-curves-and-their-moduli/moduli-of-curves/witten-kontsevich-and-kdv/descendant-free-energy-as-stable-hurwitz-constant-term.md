# The descendant free energy as the stable Hurwitz constant term

**Theorem (Kazarian–Lando, §2.2, Theorem 2.2).** For a tuple of positive integers $\mathbf b=(b_1,\ldots,b_n)$, let $h_{g;\mathbf b}$ count connected genus-$g$ ramified covers of $\mathbb P^1$ with fixed branch points, labelled preimages of local degrees $b_1,\ldots,b_n$ over one distinguished target point, and only simple ramification elsewhere. Each cover is weighted by the reciprocal of the order of its automorphism group. Put $m=2g-2+n+\sum_i b_i$, the number of simple branch points. The stable connected series in the variables $\beta,\mathbf p=(p_1,p_2,\ldots)$ is

$$
H_{\mathrm{st}}(\beta;\mathbf p)=
\sum_{\substack{g\ge 0,\ n\ge 1\;:\;2g-2+n>0}}
\ \,\sum_{b_1,\ldots,b_n\ge 1}
 h_{g;\mathbf b}\frac{\beta^m}{m!}\frac{p_{b_1}\cdots p_{b_n}}{n!}.
$$

For the descendant variables $\mathbf t=(t_0,t_1,\ldots)$, make the substitution

$$
p_b=\sum_{d\ge b-1}
\frac{(-1)^{d+1-b}}{(d+1-b)!\,b^{b-1}}
\beta^{-b-(2d+1)/3}t_d\qquad (b\ge 1),
$$

and denote the result by $G_{\mathrm{st}}$. With $q=\beta^{2/3}$, each monomial in the $t_d$ has a coefficient in $\mathbb Q[[q]]$. The coefficientwise constant term $G_{\mathrm{st}}|_{q=0}$ is the descendant free energy $F$ with the genus weight suppressed: a stable intersection $\langle\tau_{d_1}\cdots\tau_{d_n}\rangle_g$ contributes $\langle\tau_{d_1}\cdots\tau_{d_n}\rangle_g t_{d_1}\cdots t_{d_n}/n!$ in the sum over ordered tuples.

## Proof

Fix $d_1,\ldots,d_n$. Only $b_i\le d_i+1$ contribute to the corresponding coefficient. In the ELSV expansion (Kazarian–Lando, §2.1, Eq. (4)), write $a_i$ for the power of $\psi_i$ and $j$ for the index of the Hodge class $\lambda_j$, with $\lambda_0=1$. Top degree requires $\sum_i a_i+j=3g-3+n$. The exponent of $q$ after the displayed substitution is therefore $\sum_i(a_i-d_i)+j$.

Combining the ELSV factors with the substitution gives a factor $\sum_{b=1}^{d_i+1} c_{d_i b}b^{a_i}$ for each $i$, where $c_{db}=(-1)^{d+1-b}/((d+1-b)!(b-1)!)$. The finite-inversion cancellation is $\sum_{b=1}^{d+1} c_{db}b^a=\delta_{a,d}$ for $0\le a\le d$, where $\delta_{a,d}$ is $1$ if $a=d$ and $0$ otherwise (Kazarian–Lando, §2.2, Eq. (6)). If any $a_i<d_i$ then the contribution vanishes; otherwise the exponent is nonnegative. At exponent zero one must have $a_i=d_i$ for every $i$ and $j=0$, and each of the factors is $1$. This leaves exactly the pure descendant integral with the exponential generating-series multiplicity (Kazarian–Lando, §1, Eq. (1), and §2.2, proof of Theorem 2.2).

## Depends on

- [Witten's free energy $F(t_0, t_1, \dots)$ and partition function $Z_{\mathrm{WK}}$](witten-free-energy-and-tau-function.md)

## Proof depends on

- [Finite ELSV inversion for descendant intersections](finite-elsv-inversion-for-descendant-intersections.md)

## Sources

- M. E. Kazarian and S. K. Lando, *An algebro-geometric proof of Witten's conjecture*, J. Amer. Math. Soc. 20 (2007), 1079–1089, [doi:10.1090/S0894-0347-07-00566-8](https://doi.org/10.1090/S0894-0347-07-00566-8); [arXiv:math/0601760v1](https://arxiv.org/pdf/math/0601760v1), §1, Eq. (1) (p. 1), §2.1, Eqs. (3)–(4) (p. 3), and §2.2, Eqs. (6)–(8) and Theorem 2.2 with proof (pp. 4–6).
