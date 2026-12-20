# The residue-class intersection is irredundant

Let $p$ be a positive prime integer and let $n\geq 1$ be an integer. In $R=\mathbb Z[X]$, for each $j\in\{0,\ldots,p-1\}$ set $C_j=\{i\in\{0,\ldots,p^n-1\}:i\equiv j\pmod p\}$ and $Q_{n,j}=\bigcap_{i\in C_j}(p^n,X-i)$. For every $r\in\{0,\ldots,p-1\}$, omitting the component $Q_{n,r}$ strictly enlarges the intersection:

$$\bigcap_{j=0}^{p-1}Q_{n,j}\subsetneq\bigcap_{\substack{0\leq j<p\\j\neq r}}Q_{n,j}.$$

## Depends on

- [Grouping the evaluation ideals according to their radical](grouped-classes.md)

## Proof

Fix $r$ and set

$$F_r(X)=\prod_{\substack{0\leq j<p\\j\neq r}}(X-j)^n.$$

For any $j\neq r$ among the chosen representatives and any $i\in C_j$, the factor $(i-j)^n$ makes $F_r(i)$ divisible by $p^n$. The evaluation criterion $f\in(p^n,X-i)\iff p^n\mid f(i)$ thus puts $F_r$ in every $Q_{n,j}$ with $j\neq r$. But $r\in C_r$, and no factor of $F_r(r)$ is divisible by $p$, since $r$ and each $j\neq r$ are distinct representatives modulo $p$. Hence $F_r\notin Q_{n,r}$, proving strictness.

## Proof depends on

- [Contracting a prime-power condition to a single residue class](one-residue-class.md)

## Sources

- Giulio Peruginelli, [*Primary decomposition of the ideal of polynomials whose fixed divisor is divisible by a prime power*](https://arxiv.org/html/1304.7450v3), *Journal of Algebra* 398 (2014), 227–242, §3, Remark 1 and equation (3) for the evaluation criterion, and the minimality discussion immediately after equation (4) for irredundancy.
