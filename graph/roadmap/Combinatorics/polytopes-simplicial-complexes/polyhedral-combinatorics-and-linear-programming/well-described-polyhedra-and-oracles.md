# Well-described polyhedra and separation/optimization oracles

A well-described rational polyhedron pairs a polyhedron in $\mathbb{R}^n$ with a bound on the binary encoding length of its defining inequalities, supporting the strong separation and strong optimization oracle problems.

Let $n \ge 1$, and for a rational number $p / q$ in lowest terms ($q > 0$) let $\langle p/q \rangle$ denote its binary encoding length, namely $1 + \lceil \log_2(|p|+1) \rceil + \lceil \log_2(q+1) \rceil$, extended additively to rational vectors and inequalities.

1. A rational polyhedron $P \subseteq \mathbb{R}^n$ has **facet-complexity** at most $\varphi \ge n + 1$ if there exists a finite system of rational linear inequalities defining $P$ in which every inequality has encoding length at most $\varphi$ (and $\varphi \ge n + 1$ if $P = \mathbb{R}^n$). It has **vertex-complexity** at most $\nu \ge n$ if there exist finite rational sets $V, R \subseteq \mathbb{Q}^n$ with $P = \operatorname{conv}(V) + \operatorname{cone}(R)$ such that every vector in $V \cup R$ has encoding length at most $\nu$.
2. A **well-described polyhedron** is a triple $(P; n, \varphi)$ where $P \subseteq \mathbb{R}^n$ has facet-complexity at most $\varphi$.
3. The **strong separation problem** (`SSEP`) for $P$: given $y \in \mathbb{Q}^n$, either assert that $y \in P$, or output a vector $c \in \mathbb{Q}^n$ satisfying

$$
c^\top x < c^\top y \qquad \text{for all } x \in P.
$$

4. The **strong optimization problem** (`SOPT`) for $P$: given $c \in \mathbb{Q}^n$, either assert that $P = \emptyset$, or output a ray $d \in \operatorname{rec}(P) \cap \mathbb{Q}^n$ with $c^\top d > 0$, or output a vector $x^* \in P \cap \mathbb{Q}^n$ attaining $\max_{x \in P} c^\top x$.

## Depends on

- [H-polyhedron](polyhedra-and-cones-basic-definitions/h-polyhedron.md)
- [Rational polyhedron](polyhedra-and-cones-basic-definitions/is-rational-polyhedron.md)
- [Finitely generated cone](polyhedra-and-cones-basic-definitions/fg-cone.md)
- [Recession cone](polyhedra-and-cones-basic-definitions/recession-cone.md)
- [Encoding size of a linear program](../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/encoding-size-of-a-linear-program.md)

## Proof depends on

None.

## Sources

- M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*, 2nd corrected ed., Algorithms and Combinatorics 2, Springer, 1993, §2.1 Definitions (2.1.4) and (2.1.11), §6.2 Definition (6.2.2), <https://doi.org/10.1007/978-3-642-78240-4>
