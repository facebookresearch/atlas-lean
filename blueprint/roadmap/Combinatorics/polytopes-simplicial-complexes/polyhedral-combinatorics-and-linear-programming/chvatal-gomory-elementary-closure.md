# Chvátal–Gomory elementary closure and rank

The Chvátal–Gomory elementary closure of a rational polyhedron intersects all rounded valid integral-coefficient inequalities, and iterating this operator defines the Chvátal–Gomory rank needed to reach the integer hull.

Let $n \ge 0$ and let $P \subseteq \mathbb{R}^n$ be a rational polyhedron.

1. A linear inequality $c^\top x \le \lfloor \delta \rfloor$ is a **Chvátal–Gomory cut** for $P$ if $c \in \mathbb{Z}^n$, $\delta \in \mathbb{R}$, and $c^\top x \le \delta$ holds for every $x \in P$.
2. The **Chvátal–Gomory elementary closure** of $P$ is the set

$$
P' = \bigcap \bigl\{ \{ x \in \mathbb{R}^n : c^\top x \le \lfloor \delta \rfloor \} : c \in \mathbb{Z}^n,\; \delta \in \mathbb{R},\; \forall y \in P,\; c^\top y \le \delta \bigr\},
$$

with $P' = \emptyset$ whenever $P = \emptyset$. Each defining halfspace of $P'$ contains $P \cap \mathbb{Z}^n$.

3. The **iterated Chvátal–Gomory closures** are defined inductively by $P^{(0)} = P$ and $P^{(k+1)} = (P^{(k)})'$ for $k \in \mathbb{N}$.
4. The **Chvátal–Gomory rank** of $P$ is the least integer $t \ge 0$ such that $P^{(t)} = \operatorname{conv}(P \cap \mathbb{Z}^n)$ (when such a $t$ exists).

## Depends on

- [H-polyhedron](polyhedra-and-cones-basic-definitions/h-polyhedron.md)
- [Rational polyhedron](polyhedra-and-cones-basic-definitions/is-rational-polyhedron.md)

## Proof depends on

None.

## Sources

- V. Chvátal, "Edmonds polytopes and a hierarchy of combinatorial problems", *Discrete Mathematics* 4(4) (1973), 305–337, <https://doi.org/10.1016/0012-365X(73)90167-2>
- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986 (paperback 1998), Ch. 23 (§23.1), <https://www.wiley.com/en-us/Theory+of+Linear+and+Integer+Programming-p-9780471982326>
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in Mathematics 271, Springer, 2014, Ch. 5, <https://doi.org/10.1007/978-3-319-11008-0>
