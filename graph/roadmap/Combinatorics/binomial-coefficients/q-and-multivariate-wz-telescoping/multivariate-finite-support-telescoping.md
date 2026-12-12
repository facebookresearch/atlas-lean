# From a telescoped certificate to a recurrence for the multisum

Call a proper hypergeometric term $F(n, \mathbf{k})$ in $r$ summation variables, with a $k$-free recurrence of orders $(\mathbf{I}, J)$, **admissible** if for all $n > n_0$: its support $\mathcal{S}(n)$ is compact and contained in the set $\mathcal{W}(n)$ where $F$ is well defined; $\mathcal{S}(n) \subseteq \mathcal{S}(n+1) \subseteq \cdots$; and for each $j = 0, \dots, J$ and each $\mathbf{i}$ with $\lVert \mathbf{i} \rVert_\infty \le I$ the $I$-neighbourhood satisfies $T(n) + \mathbf{i} \subseteq \mathcal{W}(n - j)$, which is the zone of zeros around the support.

For an admissible term the hypergeometric polynomials $f_n(\mathbf{x}) = \sum_{\mathbf{k} \in \mathcal{S}(n)} F(n, \mathbf{k}) \mathbf{x}^{\mathbf{k}}$ satisfy a nontrivial recurrence $\sum_{j=0}^{J} \alpha_j(n, \mathbf{x}) f_{n-j}(\mathbf{x}) = 0$ whose coefficients $\alpha_j(n, \mathbf{x}) = \sum_{\mathbf{i}} \alpha(\mathbf{i}, j, n) \mathbf{x}^{\mathbf{i}}$ are polynomials in $n$ and $x_1, \dots, x_r$. Dividing out the highest power of $x_r - 1$ that divides every $\alpha_j$ and then setting $x_r = 1$, and repeating with $x_{r-1}, \dots, x_1$, leaves a nontrivial recurrence with polynomial coefficients for the multisums $S(n) = \sum_{\mathbf{k}} F(n, \mathbf{k})$.

A **proper hypergeometric term** in $r$ summation variables is a function of $(n, \mathbf{k})$ with $\mathbf{k} = (k_1, \dots, k_r) \in \mathbb{Z}^r$ of the form

$$
F(n, \mathbf{k}) = P(n, \mathbf{k})\, \left( \prod_{s=1}^{p} (a_s n + \mathbf{b}_s \cdot \mathbf{k} + c_s)! \right) \big/ \left( \prod_{s=1}^{q} (u_s n + \mathbf{v}_s \cdot \mathbf{k} + w_s)! \right)\, \prod_{i=1}^{r} \xi_i^{k_i},
$$

where $P$ is a polynomial, the $a_s, u_s$ and the entries of the integer vectors $\mathbf{b}_s, \mathbf{v}_s$ are integers, the $c_s, w_s$ are constants and the $\xi_i$ are nonzero constants. A **$k$-free recurrence** for $F$ is a relation

$$
\sum_{j=0}^{J} \sum_{0 \le \mathbf{i} \le \mathbf{I}} \alpha(\mathbf{i}, j, n)\, F(n - j, \mathbf{k} - \mathbf{i}) = 0
$$

whose coefficients $\alpha(\mathbf{i}, j, n)$ are polynomials in $n$ alone, free of $\mathbf{k}$, and not all zero.

## Depends on

- [Proper hypergeometric terms in several summation variables](multivariate-proper-hypergeometric-term.md), for the support, the well-defined set and the $I$-neighbourhood.

## Proof depends on

- [Every multivariate proper hypergeometric term has a k-free recurrence](multivariate-sister-celine-existence.md), the recurrence that is multiplied by $\mathbf{x}^{\mathbf{k}}$ and summed.

## Expansion

Two steps deserve their own pages. First, that the inner sum obtained by multiplying the $k$-free recurrence by $\mathbf{x}^{\mathbf{k}}$ and summing over $\mathbf{k} \in T(n)$ is exactly $f_{n-j}(\mathbf{x})$: every $\mathbf{y} \in \mathcal{S}(n-j)$ occurs, and every $\mathbf{k}'$ in $T(n) - \mathbf{i}$ outside $\mathcal{S}(n-j)$ contributes zero, by the third admissibility condition. Second, that dividing by the highest power of $x_t - 1$ and setting $x_t = 1$ keeps the recurrence nontrivial, which is what carries the statement from the polynomials to the sums.

## Sources

- H. S. Wilf and D. Zeilberger, "An algorithmic proof theory for hypergeometric (ordinary and '$q$') multisum/integral identities", *Invent. Math.* 108 (1992), 575-633, <https://doi.org/10.1007/BF02100618>: the admissibility conditions H1-H3 and Theorem 4.2B, §4.2, p. 29, with the passage to the sums on the same page. (Read in the authors' preprint of the paper, as posted by the second author; the published text was not checked.)
