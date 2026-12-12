# A base with no augmenting path certifies a minimiser

Throughout, $V$ is a finite set, $f$ a submodular set function on $V$, so $f(Y) + f(Z) \ge f(Y \cap Z) + f(Y \cup Z)$ for all $Y, Z \subseteq V$, normalised by $f(\emptyset) = 0$ and given by a value-giving oracle, and $x(U) = \sum_{v \in U} x(v)$ for $x \in \mathbb{R}^V$. The **base polytope** is $B_f = \{x \in \mathbb{R}^V : x(U) \le f(U) \text{ for all } U \subseteq V,\ x(V) = f(V)\}$. For a total order $\prec$ on $V$ and $v \in V$, write $v_\prec = \{u \in V : u \prec v\}$ and define the **greedy vector** $b^\prec$ by $b^\prec(v) = f(v_\prec \cup \{v\}) - f(v_\prec)$. A **lower ideal** of $\prec$ is a set $U$ with $u \in U$ and $w \prec u$ implying $w \in U$.

Let $x = \lambda_1 b^{\prec_1} + \dots + \lambda_k b^{\prec_k}$ be a convex combination of greedy vectors, let $D = (V, A)$ be the digraph with an arc $(u,v)$ whenever $u \prec_i v$ for some $i$, and set $P = \{v : x(v) > 0\}$ and $N = \{v : x(v) < 0\}$. Suppose $D$ has no directed path from $P$ to $N$, and let $U$ be the set of vertices that reach $N$ in $D$. Then $U$ minimises $f$.

Indeed $N \subseteq U$ and $U \cap P = \emptyset$, so $x(W) \ge x(U)$ for every $W \subseteq V$, and $f(W) \ge x(W)$ because $x \in B_f$, being a convex combination of greedy vectors; no arc of $D$ enters $U$, so $U$ is a lower ideal of every $\prec_i$ and hence $b^{\prec_i}(U) = f(U)$ for each $i$. Therefore $f(W) \ge x(W) \ge x(U) = \sum_i \lambda_i b^{\prec_i}(U) = f(U)$ for every $W \subseteq V$, and $f(U) = x(U) = x^{-}(V)$, the sum of the negative coordinates of $x$.

## Depends on

- [Greedy vectors of a total order lie in the base polytope](greedy-base-vectors.md), for the lower-ideal identity used on each term.

## Informally uses

- [Edmonds' submodular function minimization duality theorem](edmonds-submodular-minimization-duality.md), the duality this certificate realises.

## Proof depends on

The proof is given above.

## Sources

- A. Schrijver, "A combinatorial algorithm minimizing submodular functions in strongly polynomial time", *Journal of Combinatorial Theory, Series B* 80 (2000), 346-355, <https://doi.org/10.1006/jctb.2000.1989>, read in the published version as deposited in the author's institutional repository: §4, p. 351, Case 1 of the iteration, with the chain of inequalities (16).
