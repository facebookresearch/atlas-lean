# Proper hypergeometric terms in several summation variables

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

$F$, carrying a $k$-free recurrence of orders $(\mathbf{I}, J)$, is **admissible** if there is an $n_0$ such that for all $n > n_0$: H1, $\mathcal{S}(n)$ is compact and $\mathcal{S}(n) \subseteq \mathcal{W}(n)$; H2, $\mathcal{S}(n) \subseteq \mathcal{S}(n+1) \subseteq \cdots$; and H3, for each $j = 0, \dots, J$ and each $\mathbf{i}$ with $\lVert \mathbf{i} \rVert_\infty \le I$, $T(n) + \mathbf{i} \subseteq \mathcal{W}(n - j)$, the zone of zeros outside the support.

## Depends on

No page: the definitions are self-contained.

## Proof depends on

This is a definition.

## Sources

- H. S. Wilf and D. Zeilberger, "An algorithmic proof theory for hypergeometric (ordinary and '$q$') multisum/integral identities", *Invent. Math.* 108 (1992), 575-633, <https://doi.org/10.1007/BF02100618>, read in the published text: §4.1, p. 605, the form (4.1.2) and the $k$-free recurrence (4.1.3); §4.2, p. 609, for $\mathcal{S}(n)$, $\mathcal{W}(n)$, $T(n)$ and the admissibility conditions H1-H3.
