# A recurrence for the multisum of an admissible term

A **proper hypergeometric term** in $r$ summation variables is a function of $(n, \mathbf{k})$, $\mathbf{k} = (k_1, \dots, k_r) \in \mathbb{Z}^r$, of the form

$$
F(n, \mathbf{k}) = P(n, \mathbf{k}) \left( \prod_{s=1}^{p} (a_s n + \mathbf{b}_s \cdot \mathbf{k} + c_s)! \right) \big/ \left( \prod_{s=1}^{q} (u_s n + \mathbf{v}_s \cdot \mathbf{k} + w_s)! \right) z^{\mathbf{k}},
$$

where $P$ is a polynomial, the $a_s$, $u_s$ and the entries of $\mathbf{b}_s, \mathbf{v}_s$ are integers containing no additional parameters, the $c_s, w_s$ are integers that may involve unspecified parameters, and $z^{\mathbf{k}} = z_1^{k_1} \cdots z_r^{k_r}$. A factorial of a negative integer is read through $1/(-m)! = 0$ for $m > 0$, which is how the term vanishes off its support. A **$k$-free recurrence** for $F$, of orders $(\mathbf{I}, J)$ with $\mathbf{I} = (I, \dots, I)$, is a relation

$$
\sum_{0 \le j \le J} \sum_{\mathbf{0} \le \mathbf{i} \le \mathbf{I}} \alpha(\mathbf{i}, j, n) F(n - j, \mathbf{k} - \mathbf{i}) = 0
$$

whose coefficients $\alpha(\mathbf{i}, j, n)$ are polynomials in $n$ alone, free of $\mathbf{k}$, and not all zero; an inequality between bold quantities holds componentwise.

Two convex polyhedra in $\mathbb{R}^r$ go with such a term: the **support** $\mathcal{S}(n) = \bigcap_{s=1}^{q} \{\mathbf{k} : u_s n + \mathbf{v}_s \cdot \mathbf{k} + w_s \ge 0\}$ and the set $\mathcal{W}(n) = \bigcap_{s=1}^{p} \{\mathbf{k} : a_s n + \mathbf{b}_s \cdot \mathbf{k} + c_s \ge 0\}$ on which $F$ is well defined, with $F(n, \mathbf{k}) = 0$ for $\mathbf{k} \in \mathcal{W}(n) \setminus \mathcal{S}(n)$. For a $k$-free recurrence of orders $(\mathbf{I}, J)$, $T(n) = \{\mathbf{k} : \exists\, \mathbf{k}' \in \mathcal{S}(n) \text{ with } \lVert \mathbf{k} - \mathbf{k}' \rVert_\infty \le I\}$ is the $I$-neighbourhood of the support. (The source prints the intersection for $\mathcal{W}(n)$ over $s = 1, \dots, q$; the data $a_s, \mathbf{b}_s, c_s$ it intersects over run $s = 1, \dots, p$, and that is how it is written here.)

$F$ is **admissible** if, for all $n > n_0$: H1, $\mathcal{S}(n)$ is compact and $\mathcal{S}(n) \subseteq \mathcal{W}(n)$; H2, $\mathcal{S}(n) \subseteq \mathcal{S}(n+1) \subseteq \cdots$; and H3, for each $j = 0, \dots, J$ and each $\mathbf{i}$ with $\lVert \mathbf{i} \rVert_\infty \le I$, $T(n) + \mathbf{i} \subseteq \mathcal{W}(n - j)$, the zone of zeros outside the support.

For an admissible term the **hypergeometric polynomials** $f_n(\mathbf{x}) = \sum_{\mathbf{k} \in \mathcal{S}(n)} F(n, \mathbf{k}) \mathbf{x}^{\mathbf{k}}$ satisfy, for $n > n_0$, a nontrivial recurrence $\sum_{j=0}^{J} \alpha_j(n, \mathbf{x}) f_{n-j}(\mathbf{x}) = 0$ whose coefficients $\alpha_j(n, \mathbf{x}) = \sum_{\mathbf{0} \le \mathbf{i} \le \mathbf{I}} \alpha(\mathbf{i}, j, n) \mathbf{x}^{\mathbf{i}}$ are polynomials in $n$ and $x_1, \dots, x_r$.

Consequently the multisum $f(n) = \sum_{\mathbf{k} \in \mathcal{S}(n)} F(n, \mathbf{k})$, for $n > n_0$, satisfies a nontrivial linear homogeneous recurrence **of order $J$**, the order of the $k$-free recurrence it is admissible for, whose coefficients are polynomials in $n$.

## Depends on

- [Proper hypergeometric terms in several summation variables](multivariate-proper-hypergeometric-term.md), for the support, the well-defined set, the $I$-neighbourhood and admissibility.

## Proof depends on

- [Every multivariate proper hypergeometric term has a k-free recurrence](multivariate-sister-celine-existence.md), the recurrence that is multiplied by $\mathbf{x}^{\mathbf{k}}$ and summed.

## Expansion

Two steps deserve their own pages. First, that the inner sum obtained by multiplying the $k$-free recurrence by $\mathbf{x}^{\mathbf{k}}$ and summing over $\mathbf{k} \in T(n)$ is exactly $f_{n-j}(\mathbf{x})$: every $\mathbf{y} \in \mathcal{S}(n-j)$ occurs, and every $\mathbf{k}'$ in $T(n) - \mathbf{i}$ outside $\mathcal{S}(n-j)$ contributes zero, since H3 puts it in $\mathcal{W}(n-j) \setminus \mathcal{S}(n-j)$. Second, that dividing by the highest power of $x_t - 1$ dividing every coefficient and then setting $x_t = 1$, for $t = r, r-1, \dots, 1$, leaves a nontrivial recurrence, which is what carries the statement from the polynomials to the sums.

## Sources

- H. S. Wilf and D. Zeilberger, "An algorithmic proof theory for hypergeometric (ordinary and '$q$') multisum/integral identities", *Invent. Math.* 108 (1992), 575-633, <https://doi.org/10.1007/BF02100618>, read in the published text: Theorem 4.2B and Theorem 4.2C, §4.2, p. 610, with the hypergeometric polynomials (4.2.1) and the admissibility conditions on p. 609.
