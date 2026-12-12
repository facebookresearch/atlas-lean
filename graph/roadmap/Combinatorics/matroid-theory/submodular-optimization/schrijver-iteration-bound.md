# The distance-label iteration terminates in polynomially many steps

Throughout, $V$ is a nonempty finite set (for $V = \emptyset$ the minimiser $\emptyset$ is returned directly), its elements numbered $1, \dots, |V|$ once and for all to break ties, $f$ a submodular set function on $V$, so $f(Y) + f(Z) \ge f(Y \cap Z) + f(Y \cup Z)$ for all $Y, Z \subseteq V$, normalised by $f(\emptyset) = 0$ and given by a value-giving oracle, and $x(U) = \sum_{v \in U} x(v)$ for $x \in \mathbb{R}^V$. The **base polytope** is $B_f = \{x \in \mathbb{R}^V : x(U) \le f(U) \text{ for all } U \subseteq V,\ x(V) = f(V)\}$. For a total order $\prec$ on $V$ and $v \in V$, write $v_\prec = \{u \in V : u \prec v\}$ and define the **greedy vector** $b^\prec$ by $b^\prec(v) = f(v_\prec \cup \{v\}) - f(v_\prec)$. A **lower ideal** of $\prec$ is a set $U$ with $u \in U$ and $w \prec u$ implying $w \in U$.

The algorithm keeps $x \in B_f$ as a convex combination, with positive weights, of at most $|V|$ greedy vectors and iterates. When the digraph $D$ has a path from $P$ to $N$, let $d(v)$ be the distance in $D$ from $P$ to $v$; take $t \in N$ reachable from $P$ with $d(t)$ maximum and, among those, largest in the fixed numbering; take $s$ with $(s,t) \in A$, $d(s) = d(t) - 1$ and $s$ largest in it; let $\alpha$ be the largest $|(s,t]_{\prec_i}|$ and reorder so that $i = 1$ attains it. The subroutine writes $b^{\prec_1} + \delta(\chi^t - \chi^s)$ as a convex combination of reordered greedy vectors, with $\delta \ge 0$ possibly zero, as for modular $f$, and this moves $x$ to $y = x + \lambda_1 \delta(\chi^t - \chi^s)$; the algorithm then takes the point of the segment from $x$ to $y$ closest to $y$ with $t$-coordinate at most $0$, drops the terms of weight zero, and reduces the number of terms to at most $|V|$ within the updated support by Carathéodory's theorem.

Writing $\beta$ for the number of indices $i$ with $|(s,t]_{\prec_i}| = \alpha$, the iteration never decreases any distance, and when all distances are unchanged the tuple $(d(t), t, s, \alpha, \beta)$ strictly decreases lexicographically. Each entry is at most $|V|$ and there are at most $|V|$ pairs $(d(t), t)$, so at most $|V|^4$ iterations pass before some distance increases, and each of the $|V|$ distances can increase at most $|V|$ times: **at most $|V|^6$ iterations in all**.

## Depends on

- [Moving one element forward in a total order](order-swap-subroutine.md), the subroutine each iteration calls.
- [A base with no augmenting path certifies a minimiser](augmenting-path-optimality-certificate.md), the condition under which the iteration stops.

## Proof depends on

The proof is not broken down here.

## Expansion

Record as separate pages the two facts the bound rests on: that distances never decrease, and that the tuple $(d(t), t, s, \alpha, \beta)$ decreases lexicographically when they are unchanged. The published argument derives both from the observation that every new arc $(v,w)$ satisfies $s \preceq_1 w \prec_1 v \preceq_1 t$.

## Sources

- A. Schrijver, "A combinatorial algorithm minimizing submodular functions in strongly polynomial time", *Journal of Combinatorial Theory, Series B* 80 (2000), 346-355, <https://doi.org/10.1006/jctb.2000.1989>, read in the published version as deposited in the author's institutional repository: §4, p. 351, Case 2 with the choice of $s$ and $t$ and the Carathéodory reduction on p. 352; §5, pp. 352-353, the properties (20), (21), (22) and the bound of $|V|^6$ iterations. The acknowledgement on p. 354 credits Fleischer with improving that bound from $|V|^7$.
