# Moving one element forward in a total order

Throughout, $V$ is a finite set, $f$ a submodular set function on $V$, so $f(Y) + f(Z) \ge f(Y \cap Z) + f(Y \cup Z)$ for all $Y, Z \subseteq V$, normalised by $f(\emptyset) = 0$ and given by a value-giving oracle, and $x(U) = \sum_{v \in U} x(v)$ for $x \in \mathbb{R}^V$. The **base polytope** is $B_f = \{x \in \mathbb{R}^V : x(U) \le f(U) \text{ for all } U \subseteq V,\ x(V) = f(V)\}$. For a total order $\prec$ on $V$ and $v \in V$, write $v_\prec = \{u \in V : u \prec v\}$ and define the **greedy vector** $b^\prec$ by $b^\prec(v) = f(v_\prec \cup \{v\}) - f(v_\prec)$. A **lower ideal** of $\prec$ is a set $U$ with $u \in U$ and $w \prec u$ implying $w \in U$.

For $s \prec u$ let $\prec^{s,u}$ be the total order obtained from $\prec$ by moving $u$ to the position just before $s$, and write $(s,t]_\prec = \{v : s \prec v \preceq t\}$. The differences of greedy vectors have a fixed sign pattern:

$$
b^{\prec^{s,u}}(v) \le b^{\prec}(v) \text{ for } s \preceq v \prec u, \qquad b^{\prec^{s,u}}(u) \ge b^{\prec}(u), \qquad b^{\prec^{s,u}}(v) = b^{\prec}(v) \text{ otherwise,}
$$

which follows from the consequence $f(Y \cup \{v\}) - f(Y) \le f(X \cup \{v\}) - f(X)$ of submodularity for $X \subseteq Y$ and $v \notin Y$.

Consequently, for $s \prec t$ one can find $\delta \ge 0$ and write $b^{\prec} + \delta(\chi^{t} - \chi^{s})$ as a convex combination of the vectors $b^{\prec^{s,u}}$ for $u \in (s,t]_\prec$, in strongly polynomial time.

The argument first normalises $b^{\prec} = 0$, replacing $f(U)$ by $f(U) - b^{\prec}(U)$ for every $U$, which changes neither the problem nor the orders. After that normalisation the matrix $M$ whose rows are the vectors $b^{\prec^{s,u}}$, indexed by $u \in (s,t]_\prec$ and with columns in the order of $\prec$, is partially triangular with the signs above, and each row sums to $0$ because $b^{\prec^{s,u}}(V) = f(V) = b^{\prec}(V) = 0$. If some diagonal entry $b^{\prec^{s,u}}(u)$ vanishes, that row is identically zero and $\delta = 0$ serves. If every diagonal entry is positive, the sign pattern and the vanishing row sums let $\chi^{t} - \chi^{s}$ be written as a nonnegative combination of the rows, so $\delta(\chi^{t} - \chi^{s})$ is a convex combination of them for some $\delta > 0$; undoing the normalisation turns that into $b^{\prec} + \delta(\chi^{t} - \chi^{s}) = \sum_u \mu_u\, b^{\prec^{s,u}}$ with $\mu_u \ge 0$ summing to $1$.

Without the normalisation the rows sum to $f(V)$ rather than to $0$, and the sign pattern above is a statement about $b^{\prec^{s,u}} - b^{\prec}$, not about the rows themselves.

## Depends on

- [Greedy vectors of a total order lie in the base polytope](greedy-base-vectors.md), for the vectors being compared.

## Proof depends on

The proof is given above.

## Sources

- A. Schrijver, "A combinatorial algorithm minimizing submodular functions in strongly polynomial time", *Journal of Combinatorial Theory, Series B* 80 (2000), 346-355, <https://doi.org/10.1006/jctb.2000.1989>, read in the published version as deposited in the author's institutional repository: §3, pp. 349-350, the reordering $\prec^{s,u}$, the comparison (8) and the subroutine (12).
