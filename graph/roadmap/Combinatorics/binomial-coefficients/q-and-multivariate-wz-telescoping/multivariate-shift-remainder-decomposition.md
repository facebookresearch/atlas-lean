# Telescoping certificates from the shift-operator remainder

Let $F(n, \mathbf{k})$ be a proper hypergeometric term in $r$ summation variables. Then there are a positive integer $J$, polynomials $a_0(n), \dots, a_J(n)$, not all zero, and functions $G_1, \dots, G_r$, each of the form $G_i = R_i F$ with $R_i$ rational, such that

$$
a_0(n) F(n, \mathbf{k}) + \dots + a_J(n) F(n - J, \mathbf{k}) = \sum_{i=1}^{r} \Delta_i G_i(n, \mathbf{k})
$$

for every $(n, \mathbf{k}) \in \mathbb{N}^{r+1}$ at which $F \ne 0$ and $F$ is well defined at all of the arguments appearing in its $k$-free recurrence; $\Delta_i$ is the forward difference in the $i$th summation variable. The recurrence is nontrivial, and this identity is a certificate for the summand; it is not itself the recurrence satisfied by the sums.

A **proper hypergeometric term** in $r$ summation variables is a function of $(n, \mathbf{k})$, $\mathbf{k} = (k_1, \dots, k_r) \in \mathbb{Z}^r$, of the form

$$
F(n, \mathbf{k}) = P(n, \mathbf{k}) \left( \prod_{s=1}^{p} (a_s n + \mathbf{b}_s \cdot \mathbf{k} + c_s)! \right) \big/ \left( \prod_{s=1}^{q} (u_s n + \mathbf{v}_s \cdot \mathbf{k} + w_s)! \right) z^{\mathbf{k}},
$$

where $P$ is a polynomial, the $a_s$, $u_s$ and the entries of $\mathbf{b}_s, \mathbf{v}_s$ are integers containing no additional parameters, the $c_s, w_s$ are integers that may involve unspecified parameters, and $z^{\mathbf{k}} = z_1^{k_1} \cdots z_r^{k_r}$. A factorial of a negative integer is read through $1/(-m)! = 0$ for $m > 0$, which is how the term vanishes off its support. A **$k$-free recurrence** for $F$, of orders $(\mathbf{I}, J)$ with $\mathbf{I} = (I, \dots, I)$, is a relation

$$
\sum_{0 \le j \le J} \sum_{\mathbf{0} \le \mathbf{i} \le \mathbf{I}} \alpha(\mathbf{i}, j, n) F(n - j, \mathbf{k} - \mathbf{i}) = 0
$$

whose coefficients $\alpha(\mathbf{i}, j, n)$ are polynomials in $n$ alone, free of $\mathbf{k}$, and not all zero; an inequality between bold quantities holds componentwise.

Write $N$ for the backward shift $N f(n) = f(n-1)$ and $K_i$ for the backward shift $K_i f(\mathbf{k}) = f(k_1, \dots, k_i - 1, \dots, k_r)$. A $k$-free recurrence is then an identity $H(N, n, K_1, \dots, K_r) F(n, \mathbf{k}) = 0$ with $H$ polynomial in its arguments and free of $\mathbf{k}$.

## Depends on

- [Proper hypergeometric terms in several summation variables](multivariate-proper-hypergeometric-term.md), for the form of $F$ and of the recurrence.

## Proof depends on

- [Every multivariate proper hypergeometric term has a k-free recurrence](multivariate-sister-celine-existence.md), which supplies the operator $H$.

## Expansion

The step to record is the Taylor expansion of $H$ about $\mathbf{K} = \mathbf{1}$: writing $H(N, n, \mathbf{K}) = H(N, n, \mathbf{1}) + \sum_{i=1}^{r} (K_i - 1) V_i(N, n, \mathbf{K})$ with the $V_i$ polynomial and applying both sides to $F$ gives $H(N, n, \mathbf{1}) F = \sum_i (1 - K_i) V_i F$, a sum of **backward** differences of $V_i F$. The source's display on p. 608 is in that backward form while Theorem 4.2A on p. 609 writes forward differences $\Delta_i G_i$; taking $G_i = K_i V_i F$ rather than $G_i = V_i F$ reconciles them, and a page recording this step should take the certificates in that form.

Theorem 4.2A also asserts that the recurrence is nontrivial. The source gives no argument for that on p. 609, so a page establishing it needs a source of its own rather than a sketch here.

## Sources

- H. S. Wilf and D. Zeilberger, "An algorithmic proof theory for hypergeometric (ordinary and '$q$') multisum/integral identities", *Invent. Math.* 108 (1992), 575-633, <https://doi.org/10.1007/BF02100618>, read in the published text: Theorem 4.2A, §4.2, p. 609, with the operator form and the expansion of $H$ about $\mathbf{K} = \mathbf{1}$ on p. 608.
