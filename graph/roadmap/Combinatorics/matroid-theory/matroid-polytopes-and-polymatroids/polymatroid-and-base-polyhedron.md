# Polymatroids and submodular base polyhedra

A submodular function $f$ on a finite set $E$ with $f(\emptyset) = 0$ defines the submodular polyhedron $P(f)$, the nonnegative polymatroid $P_+(f)$ (when $f$ is monotone), and the base polyhedron $B(f)$ where the total coordinate sum attains $f(E)$.

Let $E$ be a finite set and let $f : 2^E \to \mathbb{R}$ be a submodular set function with $f(\emptyset) = 0$.

1. The **submodular polyhedron** (or **extended polymatroid**) associated with $f$ is

$$
P(f) = \bigl\{ x \in \mathbb{R}^E : x(S) \le f(S) \text{ for all } S \subseteq E \bigr\}.
$$

2. The **base polyhedron** (or **base polytope**) of $f$ is the face of $P(f)$ where $S = E$ is tight:

$$
B(f) = \bigl\{ x \in P(f) : x(E) = f(E) \bigr\}.
$$

Every vector $x \in B(f)$ satisfies $f(E) - f(E \setminus \{e\}) \le x_e \le f(\{e\})$ for all $e \in E$, so $B(f)$ is bounded (and nonemptiness is established by Edmonds' polymatroid greedy theorem).

3. When $f$ is **monotone** (nondecreasing: $S \subseteq T \implies f(S) \le f(T)$, whence $f \ge 0$), $f$ is called a **polymatroid rank function** and the **polymatroid** of $f$ is the bounded polytope

$$
P_+(f) = P(f) \cap \mathbb{R}_{\ge 0}^E = \bigl\{ x \in \mathbb{R}_{\ge 0}^E : x(S) \le f(S) \text{ for all } S \subseteq E \bigr\}.
$$

When $f = r_M$ is the rank function of a matroid $M$, the defining rank inequalities of $P_+(r_M)$ and $B(r_M)$ match the linear systems in Edmonds' matroid polytope theorem.

## Depends on

- [Submodular set function](../../../ComputerScience/algorithm-design-and-optimization/approximation-algorithms/maximum-n-times-coverage/is-submodular.md)

## Proof depends on

None.

## Sources

- J. Edmonds, "Submodular functions, matroids, and certain polyhedra", in *Combinatorial Structures and Their Applications*, Gordon and Breach, 1970, 69–87 (reprinted in *Combinatorial Optimization — Eureka, You Shrink!*, LNCS 2570, Springer, 2003, 11–26), <https://doi.org/10.1007/3-540-36478-1_2>
- S. Fujishige, *Submodular Functions and Optimization*, 2nd ed., Annals of Discrete Mathematics 58, Elsevier, 2005, §2.2–2.3, <https://www.sciencedirect.com/bookseries/annals-of-discrete-mathematics/vol/58>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. B, Algorithms and Combinatorics 24, Springer, 2003, §44.1, pp. 765–769, <https://link.springer.com/book/9783540443896>
