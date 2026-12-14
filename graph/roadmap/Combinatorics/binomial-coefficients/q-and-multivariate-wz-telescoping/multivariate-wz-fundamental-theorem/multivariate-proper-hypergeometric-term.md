# Multivariate proper hypergeometric term

A function $F(n, \mathbf{k})$ of one parameter and $d$ summation indices is a multivariate proper hypergeometric term when it factors as a polynomial times a finite ratio of factorials of integer-linear forms in $(n, \mathbf{k})$ times $\prod_{r=1}^{d}\xi_r^{k_r}$.

Let $K$ be a field of characteristic $0$ and let $d \ge 1$. A function $F(n, \mathbf{k})$ on $\mathbb{N} \times \mathbb{Z}^d$, with $\mathbf{k} = (k_1, \dots, k_d)$ and values in $K$, is a **multivariate proper hypergeometric term** if it can be written as

$$
F(n, \mathbf{k}) = P(n, \mathbf{k})\, \frac{\prod_{s=1}^{p} (a_s n + \mathbf{b}_s \cdot \mathbf{k} + c_s)!}{\prod_{s=1}^{q} (u_s n + \mathbf{v}_s \cdot \mathbf{k} + w_s)!}\, \prod_{r=1}^{d} \xi_r^{k_r},
$$

where $P \in K[n, k_1, \dots, k_d]$ is a polynomial, the $\xi_r$ lie in $K^\times$, the slopes $a_s, u_s$ and the slope vectors $\mathbf{b}_s, \mathbf{v}_s \in \mathbb{Z}^d$ are specific integers carrying no further parameters, and the offsets $c_s, w_s$ are constants, which may carry parameters.

As in one summation variable, $F$ is **well-defined** at $(n, \mathbf{k})$ when no numerator argument $a_s n + \mathbf{b}_s \cdot \mathbf{k} + c_s$ is a negative integer, and $F(n, \mathbf{k}) = 0$ when $F$ is well-defined there and either $P(n, \mathbf{k}) = 0$ or some denominator argument $u_s n + \mathbf{v}_s \cdot \mathbf{k} + w_s$ is a negative integer.

Its **slope complexity parameters** are the coordinatewise sums of the absolute slopes in the summation indices,

$$
B = \sum_{s=1}^{p}\sum_{r=1}^{d} |(\mathbf{b}_s)_r| + \sum_{s=1}^{q}\sum_{r=1}^{d} |(\mathbf{v}_s)_r|, \qquad A = \sum_{s=1}^{p} |a_s| + \sum_{s=1}^{q} |u_s|,
$$

the first of which governs the recurrence bound of the multivariate Sister Celine theorem. For $d = 1$ this is the [bivariate proper hypergeometric term](../../wilf-zeilberger-creative-telescoping/proper-hypergeometric-term.md), and $B$ is the $n$-shift bound of its $k$-free recurrence, written $I^{*}$ on the [one-variable Sister Celine page](../../wilf-zeilberger-creative-telescoping/sister-celine-k-free-recurrence-existence.md) and $J^{*}$ in *A = B*, whose recurrences shift $n$ by $j$ and $k$ by $i$.

## Depends on

Factorials of integer-linear forms in the parameter and the summation indices, over a field of characteristic $0$. The one-variable [proper hypergeometric term](../../wilf-zeilberger-creative-telescoping/proper-hypergeometric-term.md) is the case $d = 1$, linked above for comparison; this definition does not use it.

## Proof depends on

This is a definition.

## Expansion

Keep the admissible shape exact: the slopes are integers fixed by the term, while the offsets may carry parameters, and the exponential factor is one $\xi_r$ per summation index. A term presented outside this shape may still be proper after rewriting, as $1/(n + 3k + 1) = (n + 3k)!/(n + 3k + 1)!$ is in one variable.

## Sources

- H. S. Wilf and D. Zeilberger, "An algorithmic proof theory for hypergeometric (ordinary and '$q$') multisum/integral identities," *Invent. Math.* 108 (1992), 575–633 (§4), <https://doi.org/10.1007/BF02100618>.
- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), §4.5, display (4.5.2) (the admissible form of a multivariate proper hypergeometric summand) and §4.4, display (4.4.1) (the one-variable form and its well-definedness convention), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
