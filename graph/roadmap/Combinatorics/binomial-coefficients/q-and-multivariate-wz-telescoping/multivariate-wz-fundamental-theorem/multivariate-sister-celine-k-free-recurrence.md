# Multivariate Sister Celine theorem on k-free recurrences

Every multivariate proper hypergeometric term in $d$ summation indices satisfies a nontrivial $\mathbf{k}$-free recurrence, with an explicit a priori bound on its order in $n$.

Let $K$ be a field of characteristic $0$, let $d \ge 1$, and let $F(n, \mathbf{k})$ be a [multivariate proper hypergeometric term](multivariate-proper-hypergeometric-term.md) over $K$ with slope data $\mathbf{b}_1, \dots, \mathbf{b}_p$ and $\mathbf{v}_1, \dots, \mathbf{v}_q$ in $\mathbb{Z}^d$. Then there are nonnegative integers $I, J$ and polynomials $\alpha(\mathbf{i}, j, n) \in K[n]$, indexed by $\mathbf{i} \in \{0, \dots, I\}^d$ and $0 \le j \le J$ and not all zero, such that

$$
\sum_{0 \le j \le J}\ \sum_{\mathbf{i} \in \{0, \dots, I\}^d} \alpha(\mathbf{i}, j, n)\, F(n - j, \mathbf{k} - \mathbf{i}) = 0
$$

holds at every point $(n_0, \mathbf{k}_0) \in \mathbb{N} \times \mathbb{Z}^d$ at which $F(n_0, \mathbf{k}_0) \ne 0$ and every shifted value $F(n_0 - j, \mathbf{k}_0 - \mathbf{i})$ occurring in the sum is well-defined. The coefficients are **$\mathbf{k}$-free**: they are polynomials in $n$ alone.

Moreover such a recurrence exists with

$$
J = J^{*} = \left\lfloor \frac{1}{d!} \left( \sum_{s=1}^{p} \sum_{r=1}^{d} |(\mathbf{b}_s)_r| + \sum_{s=1}^{q} \sum_{r=1}^{d} |(\mathbf{v}_s)_r| \right)^{d} \right\rfloor .
$$

Here $J$ bounds the shift in $n$ and $I$ the shifts in the summation indices, as in *A = B*. For $d = 1$ this is [Sister Celine's theorem](../../wilf-zeilberger-creative-telescoping/sister-celine-k-free-recurrence-existence.md), whose $n$-shift bound $\sum_s |b_s| + \sum_s |v_s|$ — written $I^{*}$ on that page, $J^{*}$ in *A = B* — is the case $d = 1$ of the displayed bound.

## Depends on

- [Multivariate proper hypergeometric term](multivariate-proper-hypergeometric-term.md)
- [Sister Celine's theorem on k-free recurrences for proper hypergeometric terms](../../wilf-zeilberger-creative-telescoping/sister-celine-k-free-recurrence-existence.md)

## Proof depends on

- [Multivariate proper hypergeometric term](multivariate-proper-hypergeometric-term.md)
- [Sister Celine's theorem on k-free recurrences for proper hypergeometric terms](../../wilf-zeilberger-creative-telescoping/sister-celine-k-free-recurrence-existence.md)

## Expansion

The proof is the counting argument of the one-variable case in $d + 1$ indices: factor out the common factorial baseline over the finite shift box, so that the identity becomes a polynomial in $\mathbf{k}$ over $K(n)$ whose degree grows linearly in $I$ and $J$, while the number of unknown coefficients $\alpha(\mathbf{i}, j, n)$ grows like $I^d J$. Equating the coefficients of the monomials in $\mathbf{k}$ to zero gives a homogeneous linear system over $K(n)$ with more unknowns than equations once the shifts are large enough, hence a nontrivial solution, which clearing denominators moves into $K[n]$. Separate the existence statement from the explicit value of $J^{*}$: the counting argument alone gives some $J$, and the stated $J^{*}$ needs the sharper estimate of the source.

## Sources

- H. S. Wilf and D. Zeilberger, "An algorithmic proof theory for hypergeometric (ordinary and '$q$') multisum/integral identities," *Invent. Math.* 108 (1992), 575–633 (§4), <https://doi.org/10.1007/BF02100618>.
- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), §4.5, Theorem 4.5.1 with displays (4.5.3) and (4.5.4), and §4.4 (the one-variable counting proof), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
