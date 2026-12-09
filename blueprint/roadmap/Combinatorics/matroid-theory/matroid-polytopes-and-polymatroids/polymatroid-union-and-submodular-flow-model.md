# Polymatroid sums and submodular flow models

Minkowski sums of polymatroids, crossing submodular families, and the Edmonds–Giles submodular flow polyhedron generalize network circulations, polymatroid intersection, and directed cut covers inside one unified polyhedral model.

1. (**Minkowski sum of polymatroids**) Given monotone submodular functions $f_1, \dots, f_k : 2^E \to \mathbb{R}$ on a finite set $E$ with $f_i(\emptyset) = 0$, the **Minkowski sum** of their polymatroids is

$$
P_+(f_1) + \cdots + P_+(f_k) = \bigl\{ x^{(1)} + \cdots + x^{(k)} : x^{(i)} \in P_+(f_i) \text{ for } i = 1, \dots, k \bigr\}.
$$

2. (**Crossing family and crossing submodular function**) Two subsets $A, B \subseteq V$ of a finite set $V$ form a **crossing pair** if $A \cap B \ne \emptyset$, $A \cup B \ne V$, $A \setminus B \ne \emptyset$, and $B \setminus A \ne \emptyset$. A family $\mathcal{C} \subseteq 2^V$ is a **crossing family** if $A \cap B \in \mathcal{C}$ and $A \cup B \in \mathcal{C}$ for every crossing pair $A, B \in \mathcal{C}$. A function $f : \mathcal{C} \to \mathbb{R}$ is **crossing submodular** if $f(A) + f(B) \ge f(A \cap B) + f(A \cup B)$ for every crossing pair $A, B \in \mathcal{C}$.

3. (**Submodular flow polyhedron**) Given a finite directed graph $D = (V, A)$, lower and upper arc bounds $l : A \to \mathbb{R} \cup \{-\infty\}$ and $u : A \to \mathbb{R} \cup \{+\infty\}$ with $l \le u$, a crossing family $\mathcal{C} \subseteq 2^V$, and a crossing submodular function $f : \mathcal{C} \to \mathbb{R}$, a **submodular flow** is a vector $x \in \mathbb{R}^A$ satisfying

$$
l(a) \le x(a) \le u(a) \; (a \in A), \qquad x(\delta^{\mathrm{in}}(U)) - x(\delta^{\mathrm{out}}(U)) \le f(U) \; (U \in \mathcal{C}).
$$

Taking $\mathcal{C} = \{\{v\} : v \in V\}$ with $f \equiv 0$ on singletons recovers ordinary network circulations; taking $\mathcal{C}$ to be the family of directed cut shores with $f \equiv -1$ recovers dijoins; and directing a bipartite graph between two polymatroids recovers polymatroid intersection.

## Depends on

- [Polymatroids and submodular base polyhedra](polymatroid-and-base-polyhedron.md)

## Proof depends on

None.

## Sources

- J. Edmonds and R. Giles, "A min-max relation for submodular functions on graphs", *Annals of Discrete Mathematics* 1 (1977), 185–204, <https://doi.org/10.1016/S0167-5060(08)70734-9>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. B, Algorithms and Combinatorics 24, Springer, 2003, Ch. 44 (§44.6) and Ch. 60 (§60.1), <https://link.springer.com/book/9783540443896>
