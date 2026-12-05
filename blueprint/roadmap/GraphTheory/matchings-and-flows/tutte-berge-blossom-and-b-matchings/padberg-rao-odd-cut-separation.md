# Padberg–Rao separation of odd-cut inequalities

A minimum-weight odd cut with respect to any even-sized vertex subset $T$ in a nonnegative-weighted graph is attained by a fundamental cut of a Gomory–Hu tree, yielding a polynomial-time separation oracle for the odd-cut inequalities of perfect $b$-matching polytopes.

Let $G = (V, E)$ be a finite undirected graph with nonnegative edge capacities $c : E \to \mathbb{R}_{\ge 0}$, and let $T \subseteq V$ be a vertex subset of even cardinality $|T| \ge 2$. A cut $\delta(U)$ ($U \subseteq V$) is a **$T$-odd cut** if $|U \cap T|$ is odd.

1. (**Padberg–Rao minimum odd-cut theorem**) Let $H = (V, E_H)$ be a Gomory–Hu cut tree of $(G, c)$. For each tree edge $f \in E_H$, deleting $f$ from $H$ splits $V$ into two connected components $U_f$ and $V \setminus U_f$. Then

$$
\min \{ c(\delta_G(U)) : U \subseteq V,\; |U \cap T| \text{ odd} \} = \min \{ c(\delta_G(U_f)) : f \in E_H,\; |U_f \cap T| \text{ odd} \}.
$$

In particular, a minimum-weight $T$-odd cut is found in polynomial time by constructing one Gomory–Hu tree and inspecting at most $|V| - 1$ fundamental cuts.

2. (**Separation for perfect $u$-capacitated $b$-matching polytopes**) Let $b : V \to \mathbb{Z}_{\ge 0}$ with $\sum_{v \in V} b(v)$ even, let $u : E \to \mathbb{Z}_{\ge 0}$, and let $x \in \mathbb{R}^E$ satisfy $0 \le x \le u$ and $x(\delta(v)) = b(v)$ for all $v \in V$. Fix an arbitrary orientation of each edge $e \in E$ as an ordered pair $(t_e, h_e)$, and form the undirected auxiliary graph $G'$ by subdividing each $e = (t_e, h_e)$ with a new vertex $z_e$ into two edges $\{t_e, z_e\}$ of capacity $x_e$ and $\{z_e, h_e\}$ of capacity $u_e - x_e$. Define the even-sized terminal set

$$
T' = \{ z_e : u_e \text{ is odd} \} \cup \left\{ v \in V : b(v) + \sum_{e \in E :\; h_e = v} u_e \text{ is odd} \right\}.
$$

If $T' = \emptyset$, then $b(U) + u(F)$ is even for every $U \subseteq V$ and $F \subseteq \delta(U)$, so no odd-cut inequality exists; otherwise $|T'| \ge 2$ is even, and $x$ violates some odd-cut inequality $x(\delta(U) \setminus F) + u(F) - x(F) \ge 1$ ($U \subseteq V$, $F \subseteq \delta(U)$, $b(U) + u(F)$ odd) if and only if $G'$ contains a $T'$-odd cut of capacity strictly less than $1$. Thus testing membership and finding a violated inequality run in polynomial time via (1). The non-perfect case $x(\delta(v)) \le b(v)$ reduces to the perfect case by introducing a slack vertex joined to every $v \in V$ (or duplicating $G$ with slack edges).

## Proof idea

For (1), let $\delta_G(U^*)$ be a minimum-weight $T$-odd cut. Root the Gomory–Hu tree $H$ at any vertex $r \notin U^*$, and for each tree edge $f \in E_H$ let $U_f$ be the shore of $H - f$ not containing $r$. The indicator vector $\chi^{U^*} \in \mathbb{F}_2^V$ is the mod-2 sum of $\chi^{U_f}$ over all tree edges $f \in E_H$ crossing $U^*$. Since $|U^* \cap T|$ is odd, at least one crossing tree edge $f = \{a, b\}$ must have $|U_f \cap T|$ odd. Because $a$ and $b$ lie on opposite sides of $U^*$, the Gomory–Hu flow-equivalence property gives $c(\delta_G(U_f)) = \lambda_G(a, b) \le c(\delta_G(U^*))$, so $\delta_G(U_f)$ is a minimum-weight $T$-odd cut.

For (2), note first that $|T'| \equiv 2\sum_e u_e + \sum_v b(v) \equiv 0 \pmod{2}$, so $|T'|$ is even. Given any $W \subseteq V(G')$, let $U = W \cap V$. For every edge $e = (t_e, h_e)$ with both endpoints in $U$, placing $z_e \in W$ avoids cutting either half-edge (and similarly $z_e \notin W$ when both endpoints lie outside $U$). For every edge $e = (t_e, h_e) \in \delta(U)$, put $e \in F$ when either ($t_e \in U, h_e \notin U, z_e \in W$) or ($h_e \in U, t_e \notin U, z_e \notin W$), and put $e \in \delta(U) \setminus F$ otherwise. Then each $e \in F$ contributes $u_e - x_e$ to $c(\delta_{G'}(W))$ while each $e \in \delta(U) \setminus F$ contributes $x_e$, and counting modulo $2$ gives

$$
|W \cap T'| \equiv \sum_{v \in U} b(v) + \sum_{e :\; h_e \in U} u_e + \sum_{e :\; z_e \in W} u_e \equiv b(U) + u(F) \pmod{2},
$$

because every edge with both endpoints in $U$ contributes $u_e + u_e \equiv 0$, every edge in $F$ contributes $u_e$ (either via $z_e \in W$ when $t_e \in U$ or via $h_e \in U$ when $z_e \notin W$), and every edge in $\delta(U) \setminus F$ contributes $0$ or $2 u_e \equiv 0$. Hence every $T'$-odd cut of $G'$ of capacity strictly less than $1$ yields a pair $(U, F)$ with $b(U) + u(F)$ odd and slack no larger than its capacity, and conversely every violated odd pair $(U, F)$ yields a $T'$-odd cut of equal capacity.

## Depends on

- [Edmonds–Johnson b-matching polytope theorem](edmonds-johnson-b-matching-polytope.md)
- [Every symmetric submodular function has a Gomory-Hu tree](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/gomory-hu-trees/gomory-hu-existence.md)

## Proof depends on

- [Every symmetric submodular function has a Gomory-Hu tree](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/gomory-hu-trees/gomory-hu-existence.md)
- [Flow equivalence of Gomory-Hu trees](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/gomory-hu-trees/gomory-hu-flow-equivalence.md)
- [Edmonds–Johnson b-matching polytope theorem](edmonds-johnson-b-matching-polytope.md)

## Sources

- M. W. Padberg and M. R. Rao, "Odd minimum cut-sets and $b$-matchings", *Mathematics of Operations Research* 7(1) (1982), 67–80, <https://doi.org/10.1287/moor.7.1.67>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Algorithms and Combinatorics 24, Springer, 2003, Ch. 25 (§25.4) and Ch. 32 (§32.2), <https://link.springer.com/book/9783540443896>
