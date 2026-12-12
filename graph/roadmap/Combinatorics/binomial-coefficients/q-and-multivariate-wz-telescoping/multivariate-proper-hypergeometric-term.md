# Proper hypergeometric terms in several summation variables

A **proper hypergeometric term** in $r$ summation variables is a function of $(n, \mathbf{k})$ with $\mathbf{k} = (k_1, \dots, k_r) \in \mathbb{Z}^r$ of the form

$$
F(n, \mathbf{k}) = P(n, \mathbf{k})\, \left( \prod_{s=1}^{p} (a_s n + \mathbf{b}_s \cdot \mathbf{k} + c_s)! \right) \big/ \left( \prod_{s=1}^{q} (u_s n + \mathbf{v}_s \cdot \mathbf{k} + w_s)! \right)\, \prod_{i=1}^{r} \xi_i^{k_i},
$$

where $P$ is a polynomial, the $a_s, u_s$ and the entries of the integer vectors $\mathbf{b}_s, \mathbf{v}_s$ are integers, the $c_s, w_s$ are constants and the $\xi_i$ are nonzero constants. A **$k$-free recurrence** for $F$ is a relation

$$
\sum_{j=0}^{J} \sum_{0 \le \mathbf{i} \le \mathbf{I}} \alpha(\mathbf{i}, j, n)\, F(n - j, \mathbf{k} - \mathbf{i}) = 0
$$

whose coefficients $\alpha(\mathbf{i}, j, n)$ are polynomials in $n$ alone, free of $\mathbf{k}$, and not all zero.

Two convex polyhedra in $\mathbb{R}^r$ go with such a term. Its **support** is $\mathcal{S}(n) = \bigcap_{s=1}^{q} \{\mathbf{k} : u_s n + \mathbf{v}_s \cdot \mathbf{k} + w_s \ge 0\}$, and the set on which it is well defined is $\mathcal{W}(n) = \bigcap_{s=1}^{p} \{\mathbf{k} : a_s n + \mathbf{b}_s \cdot \mathbf{k} + c_s \ge 0\}$; if $\mathbf{k} \in \mathcal{W}(n) \setminus \mathcal{S}(n)$ then $F(n, \mathbf{k}) = 0$. For a $k$-free recurrence of orders $(\mathbf{I}, J)$, $T(n)$ denotes the $I$-neighbourhood $\{\mathbf{k} : \exists\, \mathbf{k}' \in \mathcal{S}(n) \text{ with } \lVert \mathbf{k} - \mathbf{k}' \rVert_\infty \le I\}$.

The degree parameter the counting argument uses is $\beta = \sum_{s=1}^{p} \sum_{t=1}^{r} |(\mathbf{b}_s)_t| + \sum_{s=1}^{q} \sum_{t=1}^{r} |(\mathbf{v}_s)_t|$, with a companion $\gamma$ built the same way from the coefficients $a_s$ and $u_s$ of $n$: a single term of the recurrence, put over the common denominator, contributes to the numerator a polynomial in $\mathbf{k}$ of degree at most $\beta I + \gamma J + \deg P$.

## Depends on

- [Proper hypergeometric term](../wilf-zeilberger-creative-telescoping/proper-hypergeometric-term.md), the one-variable case of the same form.

## Proof depends on

This is a definition.

## Sources

- H. S. Wilf and D. Zeilberger, "An algorithmic proof theory for hypergeometric (ordinary and '$q$') multisum/integral identities", *Invent. Math.* 108 (1992), 575-633, <https://doi.org/10.1007/BF02100618>: §4.1, pp. 26-27, the form (4.1.2) and the $k$-free recurrence (4.1.3); §4.2, p. 28, for $\mathcal{S}(n)$, $\mathcal{W}(n)$ and $T(n)$. (Read in the authors' preprint of the paper, as posted by the second author; the published text was not checked.)
